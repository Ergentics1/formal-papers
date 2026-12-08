module

public import PaperLib.Order.UpperLower.Covering
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Rat.Floor
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.UpperLower.Closure
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Poset Codes, Lower-Set Balls, Hyun–Kim–Singleton Bounds, and Ideal-Perfect Codes

This module develops error-correcting codes equipped with a partial order on coordinate positions
(Brualdi–Graves–Lawrence, Hyun–Kim, and Kim–Oh):

1. **Discrete order and poset metric** (`PosetCode.discreteOrder`, `PosetCode.posetSupport`,
   `PosetCode.posetWeight`, `PosetCode.posetDist`): lower closure of coordinate support, metric
   axioms, order monotonicity, and reduction to `hammingNorm` and `hammingDist`.
2. **Lower-set balls and subspace coset partitions** (`PosetCode.posetBall`,
   `PosetCode.posetZeroBall`, `PosetCode.posetZeroBallLinearEquiv`, `PosetCode.posetBallCoset`):
   dimension and cardinality of `I`-balls, coset partition `(ι → F) ⧸ posetZeroBall P I`, and
   quotient cardinality.
3. **Minimum poset distance, Hyun–Kim–Singleton bounds, and MDS / ideal-perfect codes**
   (`PosetCode.posetMinDist`, `PosetCode.IsMDSPosetCode`, `PosetCode.IsIdealPerfectPosetCode`):
   lower-set extension lemmas, Hyun–Kim–Singleton bounds, Hyun–Kim ideal-perfect and logarithmic
   characterizations of additive MDS poset codes, quotient-complement invariance
   `posetMinDist P (D \ C) = posetMinDist P D` for `2 < Nat.card (D ⧸ C.addSubgroupOf D)`,
   subfield-linear Singleton bounds, and Hyun–Kim poset existence theorems.
4. **Concrete witnesses on `Fin 3` over `ZMod 2` and `ZMod 3`**: positive MDS witness, negative
   non-MDS witness, positive quotient-complement witness, and `[D : C] = 2` counterexample.
-/

@[expose] public section

open Finset Function Pointwise Set

namespace PosetCode

/-! ### Discrete Order, Poset Support, Poset Weight, and Poset Distance -/

section PosetMetric

/-- The discrete (antichain) partial order on `ι`, in which `x ≤ y` holds iff `x = y`. -/
@[instance_reducible]
def discreteOrder (ι : Type*) : PartialOrder ι where
  le x y := x = y
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h₁, h₂⟩ ↦ h₂ h₁.symm⟩
  le_antisymm _ _ h _ := h

/-- Definitional unfolding of `PosetCode.discreteOrder`. -/
lemma discreteOrder_def (ι : Type*) :
    discreteOrder ι =
      { le := (· = ·)
        lt := fun _ _ ↦ False
        le_refl := fun _ ↦ rfl
        le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
        lt_iff_le_not_ge := fun _ _ ↦ ⟨False.elim, fun ⟨h₁, h₂⟩ ↦ h₂ h₁.symm⟩
        le_antisymm := fun _ _ h _ ↦ h } :=
  rfl

/-- Two elements are comparable in `discreteOrder ι` if and only if they are equal. -/
@[simp, grind =]
lemma discreteOrder_le_iff {ι : Type*} (x y : ι) : (discreteOrder ι).le x y ↔ x = y := Iff.rfl

/-- Strict inequality never holds in `discreteOrder ι`. -/
@[simp]
lemma discreteOrder_lt_iff {ι : Type*} (x y : ι) : (discreteOrder ι).lt x y ↔ False := Iff.rfl

/-- The `P`-poset support of a word `x : ι → A` is the lower closure of `Function.support x`
with respect to the partial order `P`. -/
def posetSupport {ι A : Type*} (P : PartialOrder ι) [Zero A] (x : ι → A) :
    @LowerSet ι P.toLE := @lowerClosure ι P.toPreorder (Function.support x)

/-- Definitional unfolding of `PosetCode.posetSupport`. -/
lemma posetSupport_def {ι A : Type*} (P : PartialOrder ι) [Zero A] (x : ι → A) :
    posetSupport P x = @lowerClosure ι P.toPreorder (Function.support x) := rfl

/-- A coordinate `i` lies in `posetSupport P x` iff some coordinate `j ≥ i` has `x j ≠ 0`. -/
@[simp, grind =]
lemma mem_posetSupport_iff {ι A : Type*} (P : PartialOrder ι) [Zero A] (x : ι → A) (i : ι) :
    i ∈ posetSupport P x ↔ ∃ j : ι, x j ≠ 0 ∧ P.le i j := by
  let _ : Preorder ι := P.toPreorder
  simp [posetSupport_def, mem_lowerClosure, Function.mem_support]

/-- The poset support of the zero word is `⊥`. -/
@[simp]
lemma posetSupport_zero {ι A : Type*} (P : PartialOrder ι) [Zero A] :
    posetSupport P (0 : ι → A) = ⊥ := by
  let _ : Preorder ι := P.toPreorder; simp [posetSupport_def]

/-- Pointwise negation preserves poset support. -/
@[simp]
lemma posetSupport_neg {ι A : Type*} (P : PartialOrder ι) [AddGroup A] (x : ι → A) :
    posetSupport P (-x) = posetSupport P x := by
  let _ : Preorder ι := P.toPreorder; simp [posetSupport_def]

/-- Poset support is subadditive with respect to lattice join. -/
lemma posetSupport_add_le {ι A : Type*} (P : PartialOrder ι) [AddZeroClass A] (x y : ι → A) :
    posetSupport P (x + y) ≤ posetSupport P x ⊔ posetSupport P y := by
  let _ : Preorder ι := P.toPreorder
  rw [posetSupport_def, posetSupport_def, posetSupport_def, ← lowerClosure_union]
  exact lowerClosure_mono (Function.support_add x y)

/-- A word has poset support contained in a lower set `I` iff its coordinate support lies in `I`. -/
lemma posetSupport_le_iff {ι A : Type*} (P : PartialOrder ι) [Zero A] (x : ι → A)
    (I : @LowerSet ι P.toLE) : posetSupport P x ≤ I ↔ Function.support x ⊆ (I : Set ι) := by
  let _ : Preorder ι := P.toPreorder; exact lowerClosure_le

/-- Coordinate support is contained in poset support. -/
lemma support_subset_posetSupport {ι A : Type*} (P : PartialOrder ι) [Zero A] (x : ι → A) :
    Function.support x ⊆ (posetSupport P x : Set ι) := by
  let _ : Preorder ι := P.toPreorder; exact subset_lowerClosure

/-- The poset support of `x` is `⊥` iff `x = 0`. -/
@[simp]
lemma posetSupport_eq_bot_iff {ι A : Type*} (P : PartialOrder ι) [Zero A] (x : ι → A) :
    posetSupport P x = ⊥ ↔ x = 0 := by
  let _ : Preorder ι := P.toPreorder
  rw [← SetLike.coe_set_eq, LowerSet.coe_bot, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ funext fun i ↦ by_contra fun hi ↦ h i ((mem_posetSupport_iff P x i).mpr
    ⟨i, hi, P.le_refl i⟩), fun hx i hi ↦ ?_⟩
  subst hx; simp at hi

/-- The `P`-poset weight of `x : ι → A` is the cardinality of its `P`-poset support. -/
noncomputable def posetWeight {ι A : Type*} (P : PartialOrder ι) [Zero A] (x : ι → A) : ℕ :=
  Nat.card (posetSupport P x)

/-- Definitional unfolding of `PosetCode.posetWeight`. -/
lemma posetWeight_def {ι A : Type*} (P : PartialOrder ι) [Zero A] (x : ι → A) :
    posetWeight P x = Nat.card (posetSupport P x) := rfl

/-- The poset weight of the zero word is `0`. -/
@[simp]
lemma posetWeight_zero {ι A : Type*} (P : PartialOrder ι) [Zero A] :
    posetWeight P (0 : ι → A) = 0 := by
  let _ : Preorder ι := P.toPreorder; rw [posetWeight_def, posetSupport_zero]; simp

/-- Pointwise negation preserves poset weight. -/
@[simp]
lemma posetWeight_neg {ι A : Type*} (P : PartialOrder ι) [AddGroup A] (x : ι → A) :
    posetWeight P (-x) = posetWeight P x := by
  rw [posetWeight_def, posetSupport_neg, posetWeight_def]

/-- Poset weight satisfies the triangle inequality on finite coordinate types. -/
lemma posetWeight_add_le {ι A : Type*} (P : PartialOrder ι) [Finite ι] [AddZeroClass A]
    (x y : ι → A) : posetWeight P (x + y) ≤ posetWeight P x + posetWeight P y := by
  let _ : Preorder ι := P.toPreorder
  have hsub : (posetSupport P (x + y) : Set ι) ⊆
      (posetSupport P x : Set ι) ∪ (posetSupport P y : Set ι) := posetSupport_add_le P x y
  rw [posetWeight_def, posetWeight_def, posetWeight_def]
  change Nat.card (posetSupport P (x + y) : Set ι) ≤
    Nat.card (posetSupport P x : Set ι) + Nat.card (posetSupport P y : Set ι)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)

/-- A word has poset weight `0` iff it is the zero word. -/
@[simp]
lemma posetWeight_eq_zero_iff {ι A : Type*} (P : PartialOrder ι) [Finite ι] [Zero A]
    (x : ι → A) : posetWeight P x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ by_contra fun hx ↦ ?_, fun hx ↦ hx ▸ posetWeight_zero P⟩
  obtain ⟨i, hi⟩ := Function.support_nonempty_iff.mpr hx
  let _ : Nonempty (posetSupport P x) := ⟨⟨i, support_subset_posetSupport P x hi⟩⟩
  have hpos : 0 < posetWeight P x := Nat.card_pos; omega

/-- A word has positive poset weight iff it is nonzero. -/
@[simp]
lemma posetWeight_pos_iff {ι A : Type*} (P : PartialOrder ι) [Finite ι] [Zero A] (x : ι → A) :
    0 < posetWeight P x ↔ x ≠ 0 := by rw [Nat.pos_iff_ne_zero, ne_eq, posetWeight_eq_zero_iff]

/-- The poset weight of any word never exceeds the number of coordinates. -/
lemma posetWeight_le_card {ι A : Type*} (P : PartialOrder ι) [Fintype ι] [Zero A] (x : ι → A) :
    posetWeight P x ≤ Fintype.card ι := by
  rw [posetWeight_def, ← @Nat.card_eq_fintype_card ι]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Poset weight is monotone with respect to strengthening the partial order. -/
lemma posetWeight_mono {ι A : Type*} {P₁ P₂ : PartialOrder ι} [Finite ι] [Zero A]
    (hP : ∀ i j, P₁.le i j → P₂.le i j) (x : ι → A) : posetWeight P₁ x ≤ posetWeight P₂ x := by
  have hsub : (posetSupport P₁ x : Set ι) ⊆ (posetSupport P₂ x : Set ι) := fun i hi ↦ by
    obtain ⟨j, hj, hij⟩ := (mem_posetSupport_iff P₁ x i).mp hi
    exact (mem_posetSupport_iff P₂ x i).mpr ⟨j, hj, hP i j hij⟩
  exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)

/-- Under `discreteOrder ι`, poset weight coincides with Hamming weight. -/
@[simp]
lemma posetWeight_discreteOrder {ι A : Type*} [Fintype ι] [Zero A] [DecidableEq A]
    (x : ι → A) : posetWeight (discreteOrder ι) x = hammingNorm x := by
  rw [posetWeight_def, hammingNorm]
  have heq : (posetSupport (discreteOrder ι) x : Set ι) =
      ((Finset.univ.filter fun i ↦ x i ≠ 0 : Finset ι) : Set ι) := by ext i; simp
  change Nat.card (posetSupport (discreteOrder ι) x : Set ι) = _
  rw [Nat.card_coe_set_eq, heq, Set.ncard_coe_finset]

/-- The `P`-poset distance between `x` and `y` is `posetWeight P (x - y)`. -/
noncomputable def posetDist {ι A : Type*} (P : PartialOrder ι) [Zero A] [Sub A]
    (x y : ι → A) : ℕ := posetWeight P (x - y)

/-- Definitional unfolding of `PosetCode.posetDist`. -/
lemma posetDist_def {ι A : Type*} (P : PartialOrder ι) [Zero A] [Sub A] (x y : ι → A) :
    posetDist P x y = posetWeight P (x - y) := rfl

/-- The poset distance from a word to itself is `0`. -/
@[simp]
lemma posetDist_self {ι A : Type*} (P : PartialOrder ι) [AddGroup A] (x : ι → A) :
    posetDist P x x = 0 := by rw [posetDist_def, sub_self, posetWeight_zero]

/-- Poset distance is symmetric. -/
lemma posetDist_comm {ι A : Type*} (P : PartialOrder ι) [AddGroup A] (x y : ι → A) :
    posetDist P x y = posetDist P y x := by
  rw [posetDist_def, posetDist_def, ← neg_sub y x, posetWeight_neg]

/-- Poset distance satisfies the triangle inequality on finite coordinate types. -/
lemma posetDist_triangle {ι A : Type*} (P : PartialOrder ι) [Finite ι] [AddGroup A]
    (x y z : ι → A) : posetDist P x z ≤ posetDist P x y + posetDist P y z := by
  rw [posetDist_def, posetDist_def, posetDist_def, ← sub_add_sub_cancel x y z]
  exact posetWeight_add_le P (x - y) (y - z)

/-- Poset distance vanishes iff the two words are equal. -/
@[simp]
lemma posetDist_eq_zero_iff {ι A : Type*} (P : PartialOrder ι) [Finite ι] [AddGroup A]
    (x y : ι → A) : posetDist P x y = 0 ↔ x = y := by
  rw [posetDist_def, posetWeight_eq_zero_iff, sub_eq_zero]

/-- Poset distance is positive iff the two words are distinct. -/
@[simp]
lemma posetDist_pos_iff {ι A : Type*} (P : PartialOrder ι) [Finite ι] [AddGroup A]
    (x y : ι → A) : 0 < posetDist P x y ↔ x ≠ y := by
  rw [Nat.pos_iff_ne_zero, ne_eq, posetDist_eq_zero_iff]

/-- Under `discreteOrder ι`, poset distance coincides with Hamming distance. -/
@[simp]
lemma posetDist_discreteOrder {ι A : Type*} [Fintype ι] [AddCommGroup A] [DecidableEq A]
    (x y : ι → A) : posetDist (discreteOrder ι) x y = hammingDist x y := by
  rw [posetDist_def, posetWeight_discreteOrder]
  classical
  rw [sub_eq_neg_add, ← hammingDist_eq_hammingNorm, hammingDist_comm]

end PosetMetric

/-! ### Poset Lower-Set Balls and Subspace Coset Partitions -/

section PosetBalls

/-- The `I`-ball centered at `u` with respect to a partial order `P` and lower set `I` consists
of all words `v` satisfying `posetSupport P (u - v) ≤ I`. -/
def posetBall {ι A : Type*} (P : PartialOrder ι) [Zero A] [Sub A]
    (I : @LowerSet ι P.toLE) (u : ι → A) : Set (ι → A) :=
  {v | posetSupport P (u - v) ≤ I}

/-- Definitional unfolding of `PosetCode.posetBall`. -/
lemma posetBall_def {ι A : Type*} (P : PartialOrder ι) [Zero A] [Sub A]
    (I : @LowerSet ι P.toLE) (u : ι → A) :
    posetBall P I u = {v | posetSupport P (u - v) ≤ I} := rfl

/-- Membership in `posetBall P I u`. -/
@[simp, grind =]
lemma mem_posetBall_iff {ι A : Type*} (P : PartialOrder ι) [Zero A] [Sub A]
    (I : @LowerSet ι P.toLE) (u v : ι → A) :
    v ∈ posetBall P I u ↔ posetSupport P (u - v) ≤ I := Iff.rfl

/-- A word `v` lies in `posetBall P I u` iff `Function.support (u - v) ⊆ I`. -/
lemma mem_posetBall_iff_support_subset {ι A : Type*} (P : PartialOrder ι) [Zero A] [Sub A]
    (I : @LowerSet ι P.toLE) (u v : ι → A) :
    v ∈ posetBall P I u ↔ Function.support (u - v) ⊆ (I : Set ι) :=
  posetSupport_le_iff P (u - v) I

/-- Every word belongs to its own `I`-ball. -/
lemma self_mem_posetBall {ι A : Type*} (P : PartialOrder ι) [AddGroup A]
    (I : @LowerSet ι P.toLE) (u : ι → A) : u ∈ posetBall P I u := by simp

/-- If `v ∈ posetBall P I u` and `ι` is finite, then `posetDist P u v ≤ Nat.card I`. -/
lemma posetDist_le_of_mem_posetBall {ι A : Type*} (P : PartialOrder ι) [Finite ι] [Zero A] [Sub A]
    {I : @LowerSet ι P.toLE} {u v : ι → A} (hv : v ∈ posetBall P I u) :
    posetDist P u v ≤ Nat.card I := by
  have hsub : (posetSupport P (u - v) : Set ι) ⊆ (I : Set ι) :=
    (mem_posetBall_iff P I u v).mp hv
  exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)

/-- The `F`-submodule of words supported inside a lower set `I`. -/
def posetZeroBall {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) : Submodule F (ι → F) where
  carrier := {v : ι → F | Function.support v ⊆ (I : Set ι)}
  zero_mem' := by simp
  add_mem' ha hb := (Function.support_add _ _).trans (Set.union_subset ha hb)
  smul_mem' c x hv := Set.mem_ofPred.mpr ((Function.support_const_smul_subset c x).trans hv)

/-- Definitional unfolding of `PosetCode.posetZeroBall`. -/
lemma posetZeroBall_def {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) :
    posetZeroBall P I =
      { carrier := {v : ι → F | Function.support v ⊆ (I : Set ι)}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ (Function.support_add _ _).trans (Set.union_subset ha hb)
        smul_mem' := fun c x hv ↦
          Set.mem_ofPred.mpr ((Function.support_const_smul_subset c x).trans hv) } := rfl

/-- Membership in `posetZeroBall P I`. -/
@[simp, grind =]
lemma mem_posetZeroBall_iff {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) (v : ι → F) :
    v ∈ posetZeroBall P I ↔ Function.support v ⊆ (I : Set ι) := Iff.rfl

/-- Membership in `posetZeroBall P I` in terms of `posetSupport`. -/
lemma mem_posetZeroBall_iff_posetSupport_le {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) (v : ι → F) :
    v ∈ posetZeroBall P I ↔ posetSupport P v ≤ I := (posetSupport_le_iff P v I).symm

/-- The carrier of `posetZeroBall P I` equals the ball `posetBall P I 0` around zero. -/
@[simp]
lemma coe_posetZeroBall {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) : (posetZeroBall (F := F) P I : Set (ι → F)) = posetBall P I 0 := by
  ext v; rw [SetLike.mem_coe, mem_posetZeroBall_iff, mem_posetBall_iff_support_subset, zero_sub,
    Function.support_neg]

/-- Linear equivalence between `posetZeroBall P I` and `I → F` by coordinate restriction. -/
noncomputable def posetZeroBallLinearEquiv {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) : posetZeroBall (F := F) P I ≃ₗ[F] (I → F) where
  toFun v i := v.1 i.1
  invFun y := ⟨fun i ↦ by classical exact if hi : i ∈ I then y ⟨i, hi⟩ else 0, by
    intro i hi
    classical
    simp only [Function.mem_support, ne_eq, dite_eq_right_iff, not_forall] at hi; exact hi.1⟩
  left_inv v := by
    ext i
    classical
    by_cases hi : i ∈ I
    · simp [hi]
    · have hv : Function.support v.1 ⊆ (I : Set ι) := v.2
      simp only [hi, ↓reduceDIte]; exact (Function.notMem_support.mp fun h ↦ hi (hv h)).symm
  right_inv y := by
    ext ⟨i, hi⟩
    classical
    simp [hi]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over a field `F`, `posetZeroBall P I` has dimension `Nat.card I`. -/
lemma finrank_posetZeroBall {ι F : Type*} (P : PartialOrder ι) [Field F] [Finite ι]
    (I : @LowerSet ι P.toLE) : Module.finrank F (posetZeroBall (F := F) P I) = Nat.card I := by
  let _ := Fintype.ofFinite I
  rw [(posetZeroBallLinearEquiv (F := F) P I).finrank_eq, Module.finrank_fintype_fun_eq_card,
    @Nat.card_eq_fintype_card I]

/-- Over a ring `F`, `posetZeroBall P I` has cardinality `(Nat.card F) ^ (Nat.card I)`. -/
lemma natCard_posetZeroBall {ι F : Type*} (P : PartialOrder ι) [Ring F] [Finite ι]
    (I : @LowerSet ι P.toLE) :
    Nat.card (posetZeroBall (F := F) P I) = (Nat.card F) ^ (Nat.card I) := by
  let _ := Fintype.ofFinite I
  rw [Nat.card_congr (posetZeroBallLinearEquiv (F := F) P I).toEquiv, Nat.card_fun,
    @Nat.card_eq_fintype_card I]

/-- Every `I`-ball `posetBall P I u` is a coset `u +ᵥ posetZeroBall P I`. -/
lemma posetBall_eq_vadd_posetZeroBall {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) (u : ι → F) :
    posetBall P I u = u +ᵥ (posetZeroBall (F := F) P I : Set (ι → F)) := by
  ext v; rw [mem_posetBall_iff_support_subset, Set.mem_vadd_set]; constructor
  · intro huv; refine ⟨v - u, ?_, add_sub_cancel u v⟩
    rw [SetLike.mem_coe, mem_posetZeroBall_iff, ← neg_sub u v, Function.support_neg]; exact huv
  · rintro ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, mem_posetZeroBall_iff] at hw; simpa [sub_add_cancel_left] using hw

/-- Every `I`-ball `posetBall P I u` has cardinality `(Nat.card F) ^ (Nat.card I)`. -/
lemma natCard_posetBall {ι F : Type*} (P : PartialOrder ι) [Ring F] [Finite ι]
    (I : @LowerSet ι P.toLE) (u : ι → F) :
    Nat.card (posetBall P I u) = (Nat.card F) ^ (Nat.card I) := by
  rw [posetBall_eq_vadd_posetZeroBall (F := F) P I u]
  have hinj : Function.Injective (fun w : posetZeroBall (F := F) P I ↦ u + w.1) :=
    fun _ _ h ↦ Subtype.ext (add_left_cancel h)
  have hsurj : Function.Surjective
      (fun w : posetZeroBall (F := F) P I ↦
        (⟨u + w.1, ⟨w.1, w.2, rfl⟩⟩ : ↥(u +ᵥ (posetZeroBall (F := F) P I : Set (ι → F))))) := by
    rintro ⟨v, w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  have heq := Nat.card_congr
    (Equiv.ofBijective _ ⟨fun _ _ h ↦ hinj (Subtype.ext_iff.mp h), hsurj⟩)
  exact heq.symm.trans (natCard_posetZeroBall (F := F) P I)

/-- Two `I`-balls coincide iff the poset support of the difference of their centers lies in `I`. -/
lemma posetBall_eq_iff {ι A : Type*} (P : PartialOrder ι) [AddGroup A]
    (I : @LowerSet ι P.toLE) (u v : ι → A) :
    posetBall P I u = posetBall P I v ↔ posetSupport P (u - v) ≤ I := by
  constructor
  · intro h; exact (mem_posetBall_iff P I u v).mp (h ▸ self_mem_posetBall P I v)
  · intro huv; rw [posetSupport_le_iff] at huv; ext w
    simp only [mem_posetBall_iff_support_subset]; constructor
    · intro huw; rw [← Function.support_neg (u - v), neg_sub] at huv
      have hvw : v - w = (v - u) + (u - w) := (sub_add_sub_cancel v u w).symm
      exact hvw ▸ (Function.support_add _ _).trans (Set.union_subset huv huw)
    · intro hvw
      have huw : u - w = (u - v) + (v - w) := (sub_add_sub_cancel u v w).symm
      exact huw ▸ (Function.support_add _ _).trans (Set.union_subset huv hvw)

/-- Any two `I`-balls are either equal or disjoint. -/
lemma posetBall_eq_or_disjoint {ι A : Type*} (P : PartialOrder ι) [AddGroup A]
    (I : @LowerSet ι P.toLE) (u v : ι → A) :
    posetBall P I u = posetBall P I v ∨ Disjoint (posetBall P I u) (posetBall P I v) := by
  by_cases hdisj : Disjoint (posetBall P I u) (posetBall P I v)
  · exact Or.inr hdisj
  · left; obtain ⟨w, huw, hvw⟩ := Set.not_disjoint_iff.mp hdisj
    rw [mem_posetBall_iff_support_subset] at huw hvw
    rw [← Function.support_neg (v - w), neg_sub] at hvw
    rw [posetBall_eq_iff, posetSupport_le_iff, ← sub_add_sub_cancel u w v]
    exact (Function.support_add _ _).trans (Set.union_subset huw hvw)

/-- The `I`-ball coset corresponding to a quotient class `q : (ι → F) ⧸ posetZeroBall P I`. -/
def posetBallCoset {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) (q : (ι → F) ⧸ posetZeroBall (F := F) P I) : Set (ι → F) :=
  Quotient.lift (posetBall P I) (fun u v huv ↦ by
    rw [posetBall_eq_iff]
    exact (mem_posetZeroBall_iff_posetSupport_le P I (u - v)).mp
      ((Submodule.Quotient.eq (posetZeroBall (F := F) P I)).mp (Quotient.sound huv))) q

/-- Evaluation of `posetBallCoset` on a quotient representative. -/
@[simp, grind =]
lemma posetBallCoset_mk {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) (u : ι → F) :
    posetBallCoset P I (Submodule.Quotient.mk u) = posetBall P I u := rfl

/-- A word `v` lies in `posetBallCoset P I q` iff its quotient class equals `q`. -/
lemma mem_posetBallCoset_iff {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) (q : (ι → F) ⧸ posetZeroBall (F := F) P I) (v : ι → F) :
    v ∈ posetBallCoset P I q ↔ Submodule.Quotient.mk v = q := by
  induction q using Submodule.Quotient.induction_on with
  | H u => rw [posetBallCoset_mk, mem_posetBall_iff, ← mem_posetZeroBall_iff_posetSupport_le,
      ← Submodule.Quotient.eq, eq_comm]

/-- The `I`-ball cosets cover the entire ambient space `ι → F`. -/
theorem iUnion_quotient_posetZeroBall {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) :
    (⋃ q : (ι → F) ⧸ posetZeroBall (F := F) P I, posetBallCoset P I q) = Set.univ := by
  ext v; simp only [Set.mem_iUnion, mem_posetBallCoset_iff, Set.mem_univ, iff_true]
  exact ⟨Submodule.Quotient.mk v, rfl⟩

/-- Distinct quotient classes in `(ι → F) ⧸ posetZeroBall P I` have disjoint `I`-ball cosets. -/
theorem pairwiseDisjoint_quotient_posetZeroBall {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) :
    (Set.univ : Set ((ι → F) ⧸ posetZeroBall (F := F) P I)).PairwiseDisjoint
      (posetBallCoset P I) := by
  intro q₁ _ q₂ _ hne; refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  rw [mem_posetBallCoset_iff] at hv₁ hv₂; exact hne (hv₁.symm.trans hv₂)

/-- The quotient `(ι → F) ⧸ posetZeroBall P I` has cardinality
`(Nat.card F) ^ (Fintype.card ι - Nat.card I)`. -/
theorem natCard_quotient_posetZeroBall {ι F : Type*} (P : PartialOrder ι)
    [Ring F] [Finite F] [Fintype ι] (I : @LowerSet ι P.toLE) :
    Nat.card ((ι → F) ⧸ posetZeroBall (F := F) P I) =
      (Nat.card F) ^ (Fintype.card ι - Nat.card I) := by
  have hmul : Nat.card ((ι → F) ⧸ posetZeroBall (F := F) P I) *
      Nat.card (posetZeroBall (F := F) P I) = Nat.card (ι → F) :=
    ((posetZeroBall (F := F) P I).toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup).symm
  rw [natCard_posetZeroBall (F := F) P I, Nat.card_fun, @Nat.card_eq_fintype_card ι] at hmul
  have hle : Nat.card I ≤ Fintype.card ι := by
    rw [← @Nat.card_eq_fintype_card ι]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.card_pos (α := F)) _)
  rw [hmul, ← pow_add, Nat.sub_add_cancel hle]

end PosetBalls

/-! ### Minimum Poset Distance, Hyun–Kim–Singleton Bound, MDS and Ideal-Perfect Codes -/

section MinimumPosetDistance

/-- The minimum `P`-poset distance of a code `C : Set (ι → A)`. For nontrivial codes it is the
infimum of `posetDist P u v` over distinct `u, v ∈ C`; for singletons it is `Fintype.card ι + 1`;
for the empty code it is `0`. -/
noncomputable def posetMinDist {ι A : Type*} (P : PartialOrder ι) [Fintype ι] [Zero A] [Sub A]
    (C : Set (ι → A)) : ℕ := by
  classical
  exact if C.Nontrivial then sInf {d | ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ posetDist P u v = d}
  else if C.Nonempty then Fintype.card ι + 1 else 0

/-- Definitional unfolding of `PosetCode.posetMinDist`. -/
lemma posetMinDist_def {ι A : Type*} (P : PartialOrder ι) [Fintype ι] [Zero A] [Sub A]
    (C : Set (ι → A)) :
    posetMinDist P C = by
      classical
      exact if C.Nontrivial then sInf {d | ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ posetDist P u v = d}
      else if C.Nonempty then Fintype.card ι + 1 else 0 := by
  classical
  rfl

/-- On a nontrivial code, `posetMinDist P C` is the infimum of pairwise poset distances. -/
lemma posetMinDist_eq_sInf_of_nontrivial {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] {C : Set (ι → A)} (hC : C.Nontrivial) :
    posetMinDist P C = sInf {d | ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ posetDist P u v = d} := by
  classical
  rw [posetMinDist_def]; split_ifs; rfl

/-- On a singleton code `{u}`, `posetMinDist P {u} = Fintype.card ι + 1`. -/
@[simp]
lemma posetMinDist_eq_of_singleton {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] (u : ι → A) : posetMinDist P ({u} : Set (ι → A)) = Fintype.card ι + 1 := by
  classical
  rw [posetMinDist_def]; split_ifs with h1 h2
  · exact absurd h1 Set.not_nontrivial_singleton
  · rfl
  · exact absurd (Set.singleton_nonempty u) h2

/-- On the empty code, `posetMinDist P ∅ = 0`. -/
@[simp]
lemma posetMinDist_empty {ι A : Type*} (P : PartialOrder ι) [Fintype ι] [Zero A] [Sub A] :
    posetMinDist P (∅ : Set (ι → A)) = 0 := by
  classical
  rw [posetMinDist_def]; split_ifs with h1 h2
  · exact absurd h1 Set.not_nontrivial_empty
  · exact absurd h2 Set.not_nonempty_empty
  · rfl

/-- `posetMinDist P C` bounds the poset distance between any two distinct codewords. -/
lemma posetMinDist_le {ι A : Type*} (P : PartialOrder ι) [Fintype ι] [Zero A] [Sub A]
    {C : Set (ι → A)} {u v : ι → A} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) :
    posetMinDist P C ≤ posetDist P u v := by
  rw [posetMinDist_eq_sInf_of_nontrivial P ⟨u, hu, v, hv, huv⟩]
  exact Nat.sInf_le ⟨u, hu, v, hv, huv, rfl⟩

/-- Every nontrivial code attains its minimum poset distance at some pair of distinct codewords. -/
lemma exists_posetDist_eq_posetMinDist {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] {C : Set (ι → A)} (hC : C.Nontrivial) :
    ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ posetDist P u v = posetMinDist P C := by
  rw [posetMinDist_eq_sInf_of_nontrivial P hC]; obtain ⟨u, hu, v, hv, huv⟩ := hC
  exact Nat.sInf_mem (s := {d | ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ posetDist P u v = d})
    ⟨posetDist P u v, u, hu, v, hv, huv, rfl⟩

/-- Lower-bound characterization of `posetMinDist P C` for a nontrivial code `C`. -/
lemma le_posetMinDist_iff {ι A : Type*} (P : PartialOrder ι) [Fintype ι] [Zero A] [Sub A]
    {C : Set (ι → A)} (hC : C.Nontrivial) {d : ℕ} :
    d ≤ posetMinDist P C ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ posetDist P u v := by
  refine ⟨fun hd u hu v hv huv ↦ hd.trans (posetMinDist_le P hu hv huv), fun hd ↦ ?_⟩
  obtain ⟨u, hu, v, hv, huv, hdist⟩ := exists_posetDist_eq_posetMinDist P hC
  exact hdist ▸ hd u hu v hv huv

/-- Every nonempty code has strictly positive minimum poset distance. -/
lemma posetMinDist_pos_of_nonempty {ι A : Type*} (P : PartialOrder ι) [Fintype ι] [AddGroup A]
    {C : Set (ι → A)} (hC : C.Nonempty) : 0 < posetMinDist P C := by
  classical
  by_cases hnt : C.Nontrivial
  · exact (le_posetMinDist_iff P hnt).mpr fun u _ v _ huv ↦ (posetDist_pos_iff P u v).mpr huv
  · rw [posetMinDist_def]; split_ifs; exact Nat.succ_pos _

/-- The minimum poset distance of any code never exceeds `Fintype.card ι + 1`. -/
lemma posetMinDist_le_card_add_one {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] (C : Set (ι → A)) : posetMinDist P C ≤ Fintype.card ι + 1 := by
  classical
  rw [posetMinDist_def]; split_ifs with hnt hne
  · obtain ⟨u, hu, v, hv, huv⟩ := hnt
    rw [← posetMinDist_eq_sInf_of_nontrivial P ⟨u, hu, v, hv, huv⟩]
    exact (posetMinDist_le P hu hv huv).trans
      ((posetWeight_le_card P (u - v)).trans (Nat.le_succ _))
  · exact le_rfl
  · exact Nat.zero_le _

/-- The minimum poset distance of a nontrivial code never exceeds `Fintype.card ι`. -/
lemma posetMinDist_le_card_of_nontrivial {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] {C : Set (ι → A)} (hC : C.Nontrivial) :
    posetMinDist P C ≤ Fintype.card ι := by
  obtain ⟨u, hu, v, hv, huv⟩ := hC
  exact (posetMinDist_le P hu hv huv).trans (posetWeight_le_card P (u - v))

/-- Passing to a nontrivial subcode cannot decrease the minimum poset distance. -/
lemma posetMinDist_le_of_subset {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] {C D : Set (ι → A)} (hC : C.Nontrivial) (hCD : C ⊆ D) :
    posetMinDist P D ≤ posetMinDist P C := by
  obtain ⟨u, hu, v, hv, huv, hdist⟩ := exists_posetDist_eq_posetMinDist P hC
  exact hdist ▸ posetMinDist_le P (hCD hu) (hCD hv) huv

/-- For a nonzero additive code `D`, `posetMinDist P D` equals the minimum poset weight of
nonzero codewords in `D`. -/
lemma posetMinDist_addSubgroup_eq_sInf {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [AddGroup A] (D : AddSubgroup (ι → A)) (hD : D ≠ ⊥) :
    posetMinDist P (D : Set (ι → A)) = sInf {d | ∃ u ∈ D, u ≠ 0 ∧ posetWeight P u = d} := by
  obtain ⟨u₀, hu₀, hu₀0⟩ := D.bot_or_exists_ne_zero.resolve_left hD
  rw [posetMinDist_eq_sInf_of_nontrivial P ⟨u₀, hu₀, 0, D.zero_mem, hu₀0⟩]; congr 1; ext d
  exact ⟨fun ⟨u, hu, v, hv, huv, h⟩ ↦ ⟨u - v, D.sub_mem hu hv, sub_ne_zero.mpr huv, h⟩,
    fun ⟨u, hu, hu0, h⟩ ↦ ⟨u, hu, 0, D.zero_mem, hu0, by rw [posetDist_def, sub_zero, h]⟩⟩

/-- A nonzero additive code attains its minimum poset distance at a nonzero codeword. -/
lemma exists_posetWeight_eq_posetMinDist {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [AddGroup A] {D : AddSubgroup (ι → A)} (hD : D ≠ ⊥) :
    ∃ u ∈ D, u ≠ 0 ∧ posetWeight P u = posetMinDist P (D : Set (ι → A)) := by
  rw [posetMinDist_addSubgroup_eq_sInf P D hD]
  obtain ⟨u, hu, hu0⟩ := D.bot_or_exists_ne_zero.resolve_left hD
  exact Nat.sInf_mem (s := {d | ∃ u ∈ D, u ≠ 0 ∧ posetWeight P u = d})
    ⟨posetWeight P u, u, hu, hu0, rfl⟩

/-- Lower-bound characterization of `posetMinDist` for a nonzero additive code by nonzero
weights. -/
lemma le_posetMinDist_addSubgroup_iff {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [AddGroup A] {D : AddSubgroup (ι → A)} (hD : D ≠ ⊥) {d : ℕ} :
    d ≤ posetMinDist P (D : Set (ι → A)) ↔ ∀ u ∈ D, u ≠ 0 → d ≤ posetWeight P u := by
  obtain ⟨u₀, hu₀, hu₀0⟩ := D.bot_or_exists_ne_zero.resolve_left hD
  rw [le_posetMinDist_iff P ⟨u₀, hu₀, 0, D.zero_mem, hu₀0⟩]
  exact ⟨fun h u hu hu0 ↦ by simpa [posetDist_def] using h u hu 0 D.zero_mem hu0,
    fun h u hu v hv huv ↦ h (u - v) (D.sub_mem hu hv) (sub_ne_zero.mpr huv)⟩

/-- Under `discreteOrder ι`, `posetMinDist` agrees with `Set.hammingMinDist` on nontrivial
codes. -/
@[simp]
lemma posetMinDist_discreteOrder {ι A : Type*} [Fintype ι] [AddCommGroup A] [DecidableEq A]
    {C : Set (ι → A)} (hC : C.Nontrivial) :
    posetMinDist (discreteOrder ι) C = Set.hammingMinDist C := by
  rw [posetMinDist_eq_sInf_of_nontrivial _ hC, Set.hammingMinDist_def]
  simp [posetDist_discreteOrder]

/-- Every finite partial order admits a lower set of any prescribed cardinality
`k ≤ Fintype.card ι`. -/
lemma exists_lowerSet_card_eq {ι : Type*} (P : PartialOrder ι) [Fintype ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ I : @LowerSet ι P.toLE, Nat.card I = k := by
  let _ := P; obtain ⟨e, he⟩ := PaperLib.Order.UpperLower.exists_linearExtension ι
  refine ⟨LowerSet.prefixChain he ⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
  let f : Fin k ≃ LowerSet.prefixChain he ⟨k, Nat.lt_succ_of_le hk⟩ :=
    { toFun := fun j ↦ ⟨e ⟨j.1, lt_of_lt_of_le j.2 hk⟩, by simp⟩
      invFun := fun x ↦ ⟨(e.symm x.1).1, x.2⟩
      left_inv := fun j ↦ Fin.ext (by simp), right_inv := fun x ↦ Subtype.ext (by simp) }
  rw [← Nat.card_congr f, Nat.card_fin]

/-- Every lower set `J` in a finite partial order extends to a lower set `I ≥ J` of any
prescribed cardinality `k` with `Nat.card J ≤ k ≤ Fintype.card ι`. -/
lemma exists_superset_lowerSet_card_eq {ι : Type*} (P : PartialOrder ι) [Fintype ι]
    (J : @LowerSet ι P.toLE) {k : ℕ} (hJk : Nat.card J ≤ k) (hk : k ≤ Fintype.card ι) :
    ∃ I : @LowerSet ι P.toLE, J ≤ I ∧ Nat.card I = k := by
  let _ := P
  classical
  let m : ℕ := k - Nat.card J
  have hJ_card : Nat.card J + Nat.card ↥(J : Set ι)ᶜ = Fintype.card ι := by
    change Nat.card (J : Set ι) + Nat.card ↥(J : Set ι)ᶜ = Fintype.card ι
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl (J : Set ι),
      @Nat.card_eq_fintype_card ι]
  have hm : m ≤ Fintype.card ↥(J : Set ι)ᶜ := by
    rw [← @Nat.card_eq_fintype_card ↥(J : Set ι)ᶜ]; omega
  obtain ⟨e, he⟩ := PaperLib.Order.UpperLower.exists_linearExtension ↥(J : Set ι)ᶜ
  let S' : Set ι := {x : ι | ∃ hx : x ∈ (J : Set ι)ᶜ, (e.symm ⟨x, hx⟩ : ℕ) < m}
  let I : LowerSet ι :=
    { carrier := (J : Set ι) ∪ S'
      lower' := fun {x y} hyx hx ↦ by
        rcases hx with hxJ | ⟨hxC, hlt⟩
        · exact Or.inl (J.lower hyx hxJ)
        · by_cases hyJ : y ∈ J
          · exact Or.inl hyJ
          · exact Or.inr ⟨hyJ, lt_of_le_of_lt (Fin.le_def.mp
              (he (show (⟨y, hyJ⟩ : ↥(J : Set ι)ᶜ) ≤ ⟨x, hxC⟩ from hyx))) hlt⟩ }
  refine ⟨I, Set.subset_union_left, ?_⟩
  have hdisj : Disjoint (J : Set ι) S' := Set.disjoint_left.mpr fun _ hxJ ⟨hxC, _⟩ ↦ hxC hxJ
  let g : Fin m ≃ S' :=
    { toFun := fun j ↦
        ⟨(e ⟨j.1, lt_of_lt_of_le j.2 hm⟩).1, (e ⟨j.1, lt_of_lt_of_le j.2 hm⟩).2, by simp⟩
      invFun := fun x ↦ ⟨(e.symm ⟨x.1, x.2.1⟩).1, x.2.2⟩
      left_inv := fun j ↦ Fin.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by
        dsimp; exact congrArg Subtype.val (e.apply_symm_apply ⟨x.1, x.2.1⟩)) }
  have hg_card : Nat.card S' = m := by rw [← Nat.card_congr g, Nat.card_fin]
  have hI_eq : Nat.card I = Nat.card J + Nat.card S' := by
    change Nat.card (I : Set ι) = Nat.card (J : Set ι) + Nat.card S'
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_union_eq hdisj
  rw [hI_eq, hg_card]; omega

/-- **Hyun–Kim–Singleton bound (sharp form)**: for any nonempty code `C` over a finite group `A`,
`Nat.card C ≤ (Nat.card A) ^ (Fintype.card ι + 1 - posetMinDist P C)`. -/
theorem natCard_le_pow_add_one_sub_posetMinDist {ι : Type*} (P : PartialOrder ι) [Fintype ι]
    {A : Type*} [Finite A] [AddGroup A] {C : Set (ι → A)} (hC : C.Nonempty) :
    Nat.card C ≤ (Nat.card A) ^ (Fintype.card ι + 1 - posetMinDist P C) := by
  by_cases hnt : C.Nontrivial
  · have hd_pos := posetMinDist_pos_of_nonempty P hC
    have hd_le := posetMinDist_le_card_of_nontrivial P hnt
    obtain ⟨I, hI_card⟩ :=
      exists_lowerSet_card_eq P (show posetMinDist P C - 1 ≤ Fintype.card ι by omega)
    let res : C → (↥(I : Set ι)ᶜ → A) := fun u i ↦ u.1 i.1
    have hinj : Function.Injective res := by
      intro u v huv; by_contra hne
      have hsupp : Function.support (u.1 - v.1) ⊆ (I : Set ι) := fun i hi ↦ by_contra fun hiC ↦
        hi (sub_eq_zero.mpr (congrFun huv ⟨i, hiC⟩))
      have hdist_le : posetDist P u.1 v.1 ≤ posetMinDist P C - 1 :=
        hI_card ▸ posetDist_le_of_mem_posetBall P ((posetSupport_le_iff P (u.1 - v.1) I).mpr hsupp)
      have hmin_le := posetMinDist_le P u.2 v.2 (fun h ↦ hne (Subtype.ext h))
      omega
    have hcard_le := Nat.card_le_card_of_injective res hinj
    have hcompl_card : Nat.card ↥(I : Set ι)ᶜ = Fintype.card ι + 1 - posetMinDist P C := by
      rw [Nat.card_coe_set_eq]; have hsum := Set.ncard_add_ncard_compl (I : Set ι)
      change Nat.card (I : Set ι) = _ at hI_card
      rw [@Nat.card_eq_fintype_card ι, ← Nat.card_coe_set_eq, hI_card] at hsum; omega
    rwa [Nat.card_fun, hcompl_card] at hcard_le
  · obtain ⟨u, hu⟩ := hC
    have hC_eq : C = {u} :=
      Set.ext fun v ↦ ⟨fun hv ↦ by_contra fun hvu ↦ hnt ⟨v, hv, u, hu, hvu⟩, fun h ↦ h ▸ hu⟩
    rw [hC_eq, posetMinDist_eq_of_singleton, Nat.sub_self, pow_zero, Nat.card_unique]

/-- **Hyun–Kim–Singleton bound**: for any nonempty code `C` over a finite group `A`,
`Nat.card C ≤ (Nat.card A) ^ (Fintype.card ι - posetMinDist P C + 1)`. -/
theorem natCard_le_pow_sub_posetMinDist_add_one {ι : Type*} (P : PartialOrder ι) [Fintype ι]
    {A : Type*} [Finite A] [AddGroup A] {C : Set (ι → A)} (hC : C.Nonempty) :
    Nat.card C ≤ (Nat.card A) ^ (Fintype.card ι - posetMinDist P C + 1) :=
  (natCard_le_pow_add_one_sub_posetMinDist P hC).trans
    (Nat.pow_le_pow_right Nat.card_pos (by omega))

/-- Multiplicative form of the Hyun–Kim–Singleton bound:
`Nat.card C * (Nat.card A) ^ posetMinDist P C ≤ (Nat.card A) ^ (Fintype.card ι + 1)`. -/
theorem natCard_mul_pow_posetMinDist_le {ι : Type*} (P : PartialOrder ι) [Fintype ι]
    {A : Type*} [Finite A] [AddGroup A] (C : Set (ι → A)) :
    Nat.card C * (Nat.card A) ^ posetMinDist P C ≤ (Nat.card A) ^ (Fintype.card ι + 1) := by
  by_cases hC : C.Nonempty
  · have h2 : Nat.card C * (Nat.card A) ^ posetMinDist P C ≤
        (Nat.card A) ^ (Fintype.card ι + 1 - posetMinDist P C) *
          (Nat.card A) ^ posetMinDist P C :=
      Nat.mul_le_mul_right _ (natCard_le_pow_add_one_sub_posetMinDist P hC)
    rwa [← pow_add, Nat.sub_add_cancel (posetMinDist_le_card_add_one P C)] at h2
  · rw [Set.not_nonempty_iff_eq_empty.mp hC]; simp

/-- A nonempty code `C` is a **Maximum Distance Separable (MDS) poset code** with respect to `P`
if it attains equality in the Hyun–Kim–Singleton bound:
`Nat.card C = (Nat.card A) ^ (Fintype.card ι + 1 - posetMinDist P C)`. -/
def IsMDSPosetCode (ι : Type*) (P : PartialOrder ι) [Fintype ι] (A : Type*) [Zero A] [Sub A]
    (C : Set (ι → A)) : Prop :=
  C.Nonempty ∧ Nat.card C = (Nat.card A) ^ (Fintype.card ι + 1 - posetMinDist P C)

/-- Definitional unfolding of `PosetCode.IsMDSPosetCode`. -/
lemma isMDSPosetCode_def (ι : Type*) (P : PartialOrder ι) [Fintype ι] (A : Type*) [Zero A] [Sub A]
    (C : Set (ι → A)) :
    IsMDSPosetCode ι P A C ↔
      C.Nonempty ∧ Nat.card C = (Nat.card A) ^ (Fintype.card ι + 1 - posetMinDist P C) := Iff.rfl

/-- For a nontrivial code `C`, `IsMDSPosetCode ι P A C` is equivalent to
`Nat.card C = (Nat.card A) ^ (Fintype.card ι - posetMinDist P C + 1)`. -/
lemma isMDSPosetCode_iff_of_nontrivial {ι : Type*} (P : PartialOrder ι) [Fintype ι]
    {A : Type*} [Zero A] [Sub A] {C : Set (ι → A)} (hC : C.Nontrivial) :
    IsMDSPosetCode ι P A C ↔
      Nat.card C = (Nat.card A) ^ (Fintype.card ι - posetMinDist P C + 1) := by
  have hle := posetMinDist_le_card_of_nontrivial P hC
  have hexp : Fintype.card ι + 1 - posetMinDist P C = Fintype.card ι - posetMinDist P C + 1 := by
    omega
  rw [isMDSPosetCode_def, hexp]; exact and_iff_right hC.nonempty

/-- Multiplicative characterization of MDS poset codes over a finite alphabet `A`:
`IsMDSPosetCode ι P A C ↔ C.Nonempty ∧ Nat.card C * (Nat.card A) ^ posetMinDist P C =
(Nat.card A) ^ (Fintype.card ι + 1)`. -/
lemma isMDSPosetCode_iff_mul {ι : Type*} (P : PartialOrder ι) [Fintype ι]
    {A : Type*} [Finite A] [Zero A] [Sub A] (C : Set (ι → A)) :
    IsMDSPosetCode ι P A C ↔
      C.Nonempty ∧
        Nat.card C * (Nat.card A) ^ posetMinDist P C = (Nat.card A) ^ (Fintype.card ι + 1) := by
  rw [isMDSPosetCode_def]; refine and_congr_right fun _ ↦ ?_
  have hpos : 0 < (Nat.card A) ^ posetMinDist P C := pow_pos Nat.card_pos _
  have hle := posetMinDist_le_card_add_one P C
  exact ⟨fun h ↦ by rw [h, ← pow_add, Nat.sub_add_cancel hle],
    fun h ↦ Nat.eq_of_mul_eq_mul_right hpos (by rw [h, ← pow_add, Nat.sub_add_cancel hle])⟩

/-- The zero singleton code `{0}` is an MDS poset code for every partial order `P`. -/
@[simp]
lemma isMDSPosetCode_singleton_zero (ι : Type*) (P : PartialOrder ι) [Fintype ι]
    (A : Type*) [Zero A] [Sub A] : IsMDSPosetCode ι P A ({0} : Set (ι → A)) := by
  rw [isMDSPosetCode_def]; refine ⟨Set.singleton_nonempty 0, ?_⟩
  rw [posetMinDist_eq_of_singleton, Nat.sub_self, pow_zero, Nat.card_unique]

/-- The full ambient word space `Set.univ` is an MDS poset code for every partial order `P`. -/
lemma isMDSPosetCode_univ (ι : Type*) (P : PartialOrder ι) [Fintype ι]
    (A : Type*) [AddGroup A] :
    IsMDSPosetCode ι P A (Set.univ : Set (ι → A)) := by
  classical
  rw [isMDSPosetCode_def]; refine ⟨Set.univ_nonempty, ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · have huniv : (Set.univ : Set (ι → A)) = {0} :=
      Set.ext fun x ↦ ⟨fun _ ↦ funext fun i ↦ hι.elim i, fun _ ↦ Set.mem_univ x⟩
    rw [huniv, posetMinDist_eq_of_singleton, Nat.sub_self, pow_zero, Nat.card_unique]
  · rcases subsingleton_or_nontrivial A with hA | hA
    · have huniv : (Set.univ : Set (ι → A)) = {0} :=
        Set.ext fun x ↦ ⟨fun _ ↦ funext fun i ↦ Subsingleton.elim (x i) 0, fun _ ↦ Set.mem_univ x⟩
      rw [huniv, posetMinDist_eq_of_singleton, Nat.sub_self, pow_zero, Nat.card_unique]
    · let _ := P; obtain ⟨e, he⟩ := PaperLib.Order.UpperLower.exists_linearExtension ι
      let i₀ : ι := e ⟨0, Fintype.card_pos⟩
      have hi₀ : ∀ j : ι, P.le j i₀ → j = i₀ := fun j hj ↦ by
        have h0 : (e.symm j : ℕ) ≤ (e.symm i₀ : ℕ) := Fin.le_def.mp (he hj)
        have h1 : e.symm i₀ = ⟨0, Fintype.card_pos⟩ := e.symm_apply_apply ⟨0, Fintype.card_pos⟩
        have h2 : (e.symm j : ℕ) = 0 := Nat.eq_zero_of_le_zero (by rw [h1] at h0; exact h0)
        exact e.symm.injective (h1 ▸ Fin.ext h2)
      obtain ⟨a, b, hab⟩ := exists_pair_ne A
      let x : ι → A := Function.const ι a; let y : ι → A := Function.update x i₀ b
      have hxy : x ≠ y := fun h ↦ hab (by
        have h0 := congrFun h i₀; dsimp [x, y] at h0; rw [Function.update_self] at h0; exact h0)
      have hge := posetMinDist_pos_of_nonempty P
        (Set.univ_nonempty : (Set.univ : Set (ι → A)).Nonempty)
      have hps : posetSupport P (x - y) ≤ @LowerSet.Iic ι P.toPreorder i₀ := by
        rw [posetSupport_le_iff]; intro j hj; by_contra hj0
        have hjne : j ≠ i₀ := fun h ↦ hj0 (h ▸ P.le_refl i₀)
        exact hj (sub_eq_zero.mpr (Function.update_of_ne hjne b x).symm)
      have hcard_iic : Nat.card (@LowerSet.Iic ι P.toPreorder i₀) = 1 := by
        have heq : ((@LowerSet.Iic ι P.toPreorder i₀ : @LowerSet ι P.toLE) : Set ι) = {i₀} :=
          Set.ext fun j ↦ ⟨fun hj ↦ hi₀ j hj, fun h ↦ h ▸ P.le_refl i₀⟩
        change Nat.card ((@LowerSet.Iic ι P.toPreorder i₀ : @LowerSet ι P.toLE) : Set ι) = 1
        rw [Nat.card_coe_set_eq, heq, Set.ncard_singleton]
      have hle : posetMinDist P (Set.univ : Set (ι → A)) ≤ 1 := by
        have h1 := posetMinDist_le P (Set.mem_univ x) (Set.mem_univ y) hxy
        have h2 := posetDist_le_of_mem_posetBall P hps; omega
      have hmin : posetMinDist P (Set.univ : Set (ι → A)) = 1 := le_antisymm hle hge
      rw [hmin, Nat.add_sub_cancel, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fun,
        @Nat.card_eq_fintype_card ι]

/-- A code `C` is **`I`-ideal-perfect** with respect to a lower set `I` if the `I`-balls centered
at codewords of `C` are pairwise disjoint and cover `Set.univ`. -/
def IsIdealPerfectPosetCode {ι A : Type*} (P : PartialOrder ι) [Zero A] [Sub A]
    (I : @LowerSet ι P.toLE) (C : Set (ι → A)) : Prop :=
  C.PairwiseDisjoint (posetBall P I) ∧ ⋃ u ∈ C, posetBall P I u = Set.univ

/-- Definitional unfolding of `PosetCode.IsIdealPerfectPosetCode`. -/
lemma isIdealPerfectPosetCode_def {ι A : Type*} (P : PartialOrder ι) [Zero A] [Sub A]
    (I : @LowerSet ι P.toLE) (C : Set (ι → A)) :
    IsIdealPerfectPosetCode P I C ↔
      C.PairwiseDisjoint (posetBall P I) ∧ ⋃ u ∈ C, posetBall P I u = Set.univ := Iff.rfl

private lemma natCard_biUnion_posetBall_of_pairwiseDisjoint {ι F : Type*} (P : PartialOrder ι)
    [Ring F] [Finite F] [Finite ι] (I : @LowerSet ι P.toLE) {C : Set (ι → F)}
    (hdisj : C.PairwiseDisjoint (posetBall P I)) :
    Nat.card ↥(⋃ u ∈ C, posetBall P I u) = Nat.card C * (Nat.card F) ^ (Nat.card I) := by
  classical
  let _ := Fintype.ofFinite ι; let s : Finset (ι → F) := C.toFinite.toFinset
  have hs_coe : (s : Set (ι → F)) = C := C.toFinite.coe_toFinset
  have hunion : (⋃ u ∈ C, posetBall P I u) =
      ↑(s.biUnion fun u ↦ (Set.toFinite (posetBall P I u)).toFinset) := by ext v; simp [s]
  have hs_disj : (s : Set (ι → F)).PairwiseDisjoint
      fun u ↦ (Set.toFinite (posetBall P I u)).toFinset := by
    intro u hu v hv huv; change Disjoint _ _; rw [Finset.disjoint_left]
    intro w hwu hwv; rw [Set.Finite.mem_toFinset] at hwu hwv
    exact Set.disjoint_left.mp (hdisj (hs_coe ▸ hu) (hs_coe ▸ hv) huv) hwu hwv
  rw [hunion, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_biUnion hs_disj]
  have hsum : (∑ u ∈ s, (Set.toFinite (posetBall P I u)).toFinset.card) =
      ∑ _u ∈ s, (Nat.card F) ^ (Nat.card I) := Finset.sum_congr rfl fun u _ ↦ by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← Nat.card_coe_set_eq]
    exact natCard_posetBall (F := F) P I u
  rw [hsum, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, hs_coe, Nat.card_coe_set_eq]

/-- Cardinality characterization of ideal-perfect poset codes over a finite ring `F`. -/
lemma isIdealPerfectPosetCode_iff_card {ι F : Type*} (P : PartialOrder ι) [Ring F] [Finite F]
    [Fintype ι] (I : @LowerSet ι P.toLE) (C : Set (ι → F)) :
    IsIdealPerfectPosetCode P I C ↔
      C.PairwiseDisjoint (posetBall P I) ∧
        Nat.card C * (Nat.card F) ^ (Nat.card I) = (Nat.card F) ^ (Fintype.card ι) := by
  rw [isIdealPerfectPosetCode_def]; refine and_congr_right fun hdisj ↦ ?_
  have hcard := natCard_biUnion_posetBall_of_pairwiseDisjoint P I hdisj
  have huniv_card : Nat.card (Set.univ : Set (ι → F)) = (Nat.card F) ^ (Fintype.card ι) := by
    rw [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fun, @Nat.card_eq_fintype_card ι]
  have huniv : (⋃ u ∈ C, posetBall P I u) = Set.univ ↔
      Nat.card ↥(⋃ u ∈ C, posetBall P I u) = (Nat.card F) ^ (Fintype.card ι) := by
    rw [← huniv_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact ⟨fun h ↦ by rw [h],
      fun h ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ _) h.ge (Set.toFinite _)⟩
  rw [huniv, hcard]

/-- **Hyun–Kim characterization of additive MDS poset codes**: an additive code `D ≤ ι → F`
over a finite field `F` is an MDS poset code with respect to `P` if and only if there exists
`k : ℕ` such that `Nat.card D = (Nat.card F) ^ k` and `D` is `I`-ideal-perfect for every lower
set `I` of cardinality `Fintype.card ι - k`. -/
theorem isMDSPosetCode_addSubgroup_iff_forall_isIdealPerfectPosetCode {ι F : Type*}
    (P : PartialOrder ι) [Fintype ι] [Field F] [Finite F] (D : AddSubgroup (ι → F)) :
    IsMDSPosetCode ι P F (D : Set (ι → F)) ↔
      ∃ k : ℕ, Nat.card D = (Nat.card F) ^ k ∧
        ∀ I : @LowerSet ι P.toLE, Nat.card I = Fintype.card ι - k →
          IsIdealPerfectPosetCode P I (D : Set (ι → F)) := by
  have hD_coe : Nat.card (D : Set (ι → F)) = Nat.card D := Nat.card_coe_set_eq (D : Set (ι → F))
  constructor
  · rintro ⟨_, hcard⟩
    refine ⟨Fintype.card ι + 1 - posetMinDist P (D : Set (ι → F)), hD_coe ▸ hcard, fun I hI ↦ ?_⟩
    rw [isIdealPerfectPosetCode_iff_card]
    have hdisj : (D : Set (ι → F)).PairwiseDisjoint (posetBall P I) := fun u hu v hv huv ↦ by
      rcases posetBall_eq_or_disjoint P I u v with heq | hdisj
      · exfalso
        have hdist_le := posetDist_le_of_mem_posetBall P ((posetBall_eq_iff P I u v).mp heq)
        have hd_le := posetMinDist_le_card_of_nontrivial P ⟨u, hu, v, hv, huv⟩
        have hmin_le := posetMinDist_le P hu hv huv
        have hpos := posetMinDist_pos_of_nonempty P ⟨0, D.zero_mem⟩; rw [hI] at hdist_le; omega
      · exact hdisj
    refine ⟨hdisj, ?_⟩
    have hpos := posetMinDist_pos_of_nonempty P ⟨0, D.zero_mem⟩
    have hk_le : Fintype.card ι + 1 - posetMinDist P (D : Set (ι → F)) ≤ Fintype.card ι :=
      Nat.sub_le_of_le_add (Nat.add_le_add_left hpos _)
    change Nat.card (D : Set (ι → F)) * (Nat.card F) ^ (Nat.card I) = _
    rw [hcard, hI, ← pow_add, Nat.add_sub_of_le hk_le]
  · rintro ⟨k, hcard, hperf⟩
    rw [isMDSPosetCode_def]; refine ⟨⟨0, D.zero_mem⟩, ?_⟩
    have hq : 1 < Nat.card F := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have hk_le : k ≤ Fintype.card ι := by
      have hle : (Nat.card F) ^ k ≤ (Nat.card F) ^ (Fintype.card ι) := by
        rw [← hcard, ← @Nat.card_eq_fintype_card ι, ← Nat.card_fun]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      exact (Nat.pow_le_pow_iff_right hq).mp hle
    by_cases hk0 : k = 0
    · subst hk0; rw [pow_zero] at hcard
      let _ : Subsingleton D := Finite.card_le_one_iff_subsingleton.mp hcard.le
      have hD_bot : D = ⊥ := eq_bot_iff.mpr fun x hx ↦
        congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : D) 0)
      have hD_set : (D : Set (ι → F)) = {0} := by rw [hD_bot]; ext x; simp
      rw [hD_set, posetMinDist_eq_of_singleton, Nat.sub_self, pow_zero, Nat.card_unique]
    · have hD_ne : D ≠ ⊥ := fun hbot ↦ by
        rw [hbot] at hcard; simp only [Nat.card_unique] at hcard
        rcases Nat.pow_eq_one.mp hcard.symm with h1 | rfl <;> [omega; exact hk0 rfl]
      have hd_ge : Fintype.card ι - k + 1 ≤ posetMinDist P (D : Set (ι → F)) := by
        rw [le_posetMinDist_addSubgroup_iff P hD_ne]; intro u hu hu0; by_contra! hlt
        have hle : Nat.card (posetSupport P u) ≤ Fintype.card ι - k := by
          rw [← posetWeight_def]; omega
        obtain ⟨I, huI, hI_card⟩ :=
          exists_superset_lowerSet_card_eq P (posetSupport P u) hle (Nat.sub_le _ _)
        have hdisj := (hperf I hI_card).1 hu D.zero_mem hu0
        have h0_mem : u ∈ posetBall P I 0 := by
          rw [mem_posetBall_iff, zero_sub, posetSupport_neg]; exact huI
        exact Set.disjoint_left.mp hdisj (self_mem_posetBall P I u) h0_mem
      have hd_le : posetMinDist P (D : Set (ι → F)) ≤ Fintype.card ι - k + 1 := by
        have hbound := natCard_le_pow_add_one_sub_posetMinDist P (C := (D : Set (ι → F)))
          ⟨0, D.zero_mem⟩
        rw [hD_coe, hcard, Nat.pow_le_pow_iff_right hq] at hbound; omega
      have hd_eq := le_antisymm hd_le hd_ge; rw [hd_eq, hD_coe, hcard]; congr 1; omega

/-- Logarithmic form of the Hyun–Kim characterization of additive MDS poset codes over a finite
field `F`. -/
theorem isMDSPosetCode_addSubgroup_iff_logb {ι F : Type*}
    (P : PartialOrder ι) [Fintype ι] [Field F] [Finite F] (D : AddSubgroup (ι → F)) :
    IsMDSPosetCode ι P F (D : Set (ι → F)) ↔
      (∃ k : ℤ, Real.logb (Nat.card F) (Nat.card D) = k) ∧
        ∀ I : @LowerSet ι P.toLE,
          (Nat.card I : ℝ) = Fintype.card ι - Real.logb (Nat.card F) (Nat.card D) →
          IsIdealPerfectPosetCode P I (D : Set (ι → F)) := by
  rw [isMDSPosetCode_addSubgroup_iff_forall_isIdealPerfectPosetCode]
  have hq_nat : 1 < Nat.card F := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hq_real : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast hq_nat
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hq_ne : (Nat.card F : ℝ) ≠ 1 := by linarith
  have hD_pos : 0 < Nat.card D := Nat.card_pos
  have hD_real : (0 : ℝ) < (Nat.card D : ℝ) := by exact_mod_cast hD_pos
  have hk_bound : ∀ k : ℕ, Nat.card D = (Nat.card F) ^ k → k ≤ Fintype.card ι := fun k hk ↦ by
    have hle : (Nat.card F) ^ k ≤ (Nat.card F) ^ (Fintype.card ι) := by
      rw [← hk, ← @Nat.card_eq_fintype_card ι, ← Nat.card_fun]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    exact (Nat.pow_le_pow_iff_right hq_nat).mp hle
  constructor
  · rintro ⟨k, hcard, hperf⟩
    have hlog : Real.logb (Nat.card F) (Nat.card D) = ((k : ℤ) : ℝ) := by
      rw [hcard, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq_real, mul_one,
        Int.cast_natCast]
    refine ⟨⟨k, hlog⟩, fun I hI ↦ hperf I ?_⟩
    rw [hlog, Int.cast_natCast] at hI
    exact Nat.cast_injective (hI.trans (Nat.cast_sub (hk_bound k hcard)).symm)
  · rintro ⟨⟨k, hk⟩, hperf⟩
    have hk_nonneg : 0 ≤ k := by
      have h1 : (1 : ℝ) ≤ (Nat.card D : ℝ) := by exact_mod_cast hD_pos
      have hlog_nonneg := Real.logb_nonneg hq_real h1; rw [hk] at hlog_nonneg
      exact_mod_cast hlog_nonneg
    lift k to ℕ using hk_nonneg
    have hpow_real : ((Nat.card F : ℝ)) ^ (k : ℝ) = (Nat.card D : ℝ) := by
      have hrb := Real.rpow_logb hq_pos hq_ne hD_real; simpa [hk] using hrb
    have hcard : Nat.card D = (Nat.card F) ^ k := by
      have h1 : ((Nat.card F ^ k : ℕ) : ℝ) = (Nat.card D : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]; exact hpow_real
      exact (Nat.cast_injective h1).symm
    refine ⟨k, hcard, fun I hI ↦ hperf I ?_⟩
    rw [hk, Int.cast_natCast, hI, Nat.cast_sub (hk_bound k hcard)]

/-- When `C ≤ D` are additive codes and `2 < Nat.card (D ⧸ C.addSubgroupOf D)`, removing `C`
from `D` leaves the minimum poset distance unchanged:
`posetMinDist P (D \ C) = posetMinDist P D`. -/
theorem posetMinDist_sdiff_eq_of_two_lt_natCard_quotient {ι : Type*} (P : PartialOrder ι)
    [Fintype ι] {A : Type*} [AddCommGroup A] {C D : AddSubgroup (ι → A)}
    (hCD : C ≤ D) (hquot : 2 < Nat.card (D ⧸ C.addSubgroupOf D)) :
    posetMinDist P ((D : Set (ι → A)) \ C) = posetMinDist P (D : Set (ι → A)) := by
  classical
  let Q := D ⧸ C.addSubgroupOf D; have hquot' : 2 < Nat.card Q := hquot
  have hQ_fin : Finite Q := Nat.finite_of_card_ne_zero (by omega); let _ := Fintype.ofFinite Q
  have hQ_card : 2 < Fintype.card Q := by simpa [@Nat.card_eq_fintype_card Q] using hquot'
  have hD_ne : D ≠ ⊥ := fun hbot ↦ by
    subst hbot
    have hsub : Subsingleton (↥(⊥ : AddSubgroup (ι → A)) ⧸ C.addSubgroupOf ⊥) :=
      ⟨fun a b ↦ by
        induction a using QuotientAddGroup.induction_on with
        | H x => induction b using QuotientAddGroup.induction_on with
          | H y => exact congrArg QuotientAddGroup.mk (Subsingleton.elim x y)⟩
    have heq1 := Nat.card_of_subsingleton (0 : ↥(⊥ : AddSubgroup (ι → A)) ⧸ C.addSubgroupOf ⊥)
    omega
  have exists_coset_avoid : ∀ q₀ : Q, ∃ x : D, (QuotientAddGroup.mk x : Q) ≠ 0 ∧
      (QuotientAddGroup.mk x : Q) ≠ q₀ := fun q₀ ↦ by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt Finset.card_le_two hQ_card : ({0, q₀} : Finset Q).card < Fintype.card Q)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q; exact ⟨x, hq.1, hq.2⟩
  obtain ⟨w, hwD, hw0, hw_min⟩ := exists_posetWeight_eq_posetMinDist P hD_ne
  obtain ⟨⟨x, hxD⟩, hx_ne0, hx_ne⟩ := exists_coset_avoid (-(QuotientAddGroup.mk ⟨w, hwD⟩ : Q))
  have hxC : x ∉ C := fun h ↦ hx_ne0 ((QuotientAddGroup.eq_zero_iff (⟨x, hCD h⟩ : D)).mpr h)
  have hxwD : x + w ∈ D := D.add_mem hxD hwD
  have hxwC : x + w ∉ C := fun h ↦ by
    have h0 : (QuotientAddGroup.mk ⟨x + w, hxwD⟩ : Q) = 0 :=
      (QuotientAddGroup.eq_zero_iff (⟨x + w, hxwD⟩ : D)).mpr
        (show (⟨x + w, hxwD⟩ : D) ∈ C.addSubgroupOf D from h)
    have heq : (QuotientAddGroup.mk ⟨x, hxD⟩ : Q) + QuotientAddGroup.mk ⟨w, hwD⟩ = 0 := by
      rw [← QuotientAddGroup.mk_add]; exact h0
    exact hx_ne (eq_neg_of_add_eq_zero_left heq)
  have hne : x + w ≠ x := fun h ↦ hw0 (add_left_cancel (h.trans (add_zero x).symm))
  have hxw_mem : x + w ∈ (D : Set (ι → A)) \ C := ⟨hxwD, hxwC⟩
  have hx_mem : x ∈ (D : Set (ι → A)) \ C := ⟨hxD, hxC⟩
  have hsdiff_nt : ((D : Set (ι → A)) \ C).Nontrivial := ⟨x + w, hxw_mem, x, hx_mem, hne⟩
  refine le_antisymm ?_ (posetMinDist_le_of_subset P hsdiff_nt Set.sdiff_subset)
  have hle1 := posetMinDist_le P hxw_mem hx_mem hne
  have hdist : posetDist P (x + w) x = posetWeight P w := by rw [posetDist_def, add_sub_cancel_left]
  exact hle1.trans (hdist ▸ hw_min.le)

/-- Multiplicative form of the subfield-linear Singleton bound: for a field extension `E / F` of
finite degree and an `F`-subspace `D ≤ ι → E`,
`Module.finrank F D ≤ (Fintype.card ι + 1 - posetMinDist P D) * Module.finrank F E`. -/
lemma finrank_le_sub_posetMinDist_mul_finrank {ι F E : Type*} (P : PartialOrder ι) [Fintype ι]
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] (D : Submodule F (ι → E)) :
    Module.finrank F D ≤
      (Fintype.card ι + 1 - posetMinDist P (D : Set (ι → E))) * Module.finrank F E := by
  by_cases hD : D = ⊥
  · subst hD; simp
  · have hD_sub : D.toAddSubgroup ≠ ⊥ :=
      fun h ↦ hD (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp h x)
    have hnt : (D : Set (ι → E)).Nontrivial := by
      obtain ⟨u, hu, hu0⟩ := D.toAddSubgroup.bot_or_exists_ne_zero.resolve_left hD_sub
      exact ⟨u, hu, 0, D.zero_mem, hu0⟩
    have hd_pos := posetMinDist_pos_of_nonempty P ⟨0, D.zero_mem⟩
    have hd_le := posetMinDist_le_card_of_nontrivial P hnt
    obtain ⟨I, hI_card⟩ := exists_lowerSet_card_eq P (show posetMinDist P (D : Set (ι → E)) - 1 ≤
      Fintype.card ι by omega)
    let _ := Fintype.ofFinite ↥(I : Set ι)ᶜ
    let res : D →ₗ[F] (↥(I : Set ι)ᶜ → E) :=
      { toFun := fun u i ↦ u.1 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective res := by
      rw [injective_iff_map_eq_zero]; intro u hu; by_contra hu0
      have hu0' : u.1 ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
      have hsupp : Function.support u.1 ⊆ (I : Set ι) := fun i hi ↦ by_contra fun hiC ↦
        hi (congrFun hu ⟨i, hiC⟩)
      have hle : posetSupport P u.1 ≤ I := (posetSupport_le_iff P u.1 I).mpr hsupp
      have hwt_le : posetWeight P u.1 ≤ posetMinDist P (D : Set (ι → E)) - 1 := by
        rw [← hI_card, posetWeight_def]
        exact Nat.card_le_card_of_injective (Set.inclusion hle) (Set.inclusion_injective hle)
      have hmin_le : posetMinDist P (D : Set (ι → E)) ≤ posetWeight P u.1 :=
        (le_posetMinDist_addSubgroup_iff P hD_sub).mp le_rfl u.1 u.2 hu0'
      omega
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hfin
    have hcompl_card : Fintype.card ↥(I : Set ι)ᶜ =
        Fintype.card ι + 1 - posetMinDist P (D : Set (ι → E)) := by
      have hsum := Set.ncard_add_ncard_compl (I : Set ι); change Nat.card (I : Set ι) = _ at hI_card
      rw [@Nat.card_eq_fintype_card ι, ← Nat.card_coe_set_eq, hI_card,
        ← Set.fintypeCard_eq_ncard (I : Set ι)ᶜ] at hsum; omega
    rwa [hcompl_card] at hfin

/-- **Subfield-linear Singleton bound (ceiling form in `ℤ`)**: for a finite-degree field
extension `E / F` and an `F`-subspace `D ≤ ι → E`,
`(posetMinDist P (D : Set (ι → E)) : ℤ) ≤
  Fintype.card ι - Nat.ceil ((Module.finrank F D : ℚ) / Module.finrank F E) + 1`. -/
theorem posetMinDist_le_ceil_of_subfield_linear {ι F E : Type*} (P : PartialOrder ι) [Fintype ι]
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] (D : Submodule F (ι → E)) :
    (posetMinDist P (D : Set (ι → E)) : ℤ) ≤
      Fintype.card ι - Nat.ceil ((Module.finrank F D : ℚ) / Module.finrank F E) + 1 := by
  have hmul := finrank_le_sub_posetMinDist_mul_finrank P D
  have hr_q : (0 : ℚ) < (Module.finrank F E : ℚ) :=
    by exact_mod_cast (Module.finrank_pos (R := F) (M := E))
  have hdiv : (Module.finrank F D : ℚ) / Module.finrank F E ≤
      ((Fintype.card ι + 1 - posetMinDist P (D : Set (ι → E)) : ℕ) : ℚ) := by
    rw [div_le_iff₀ hr_q]; exact_mod_cast hmul
  have hceil := Nat.ceil_le.mpr hdiv
  have hd_le := posetMinDist_le_card_add_one P (D : Set (ι → E)); omega

/-- **Subfield-linear Singleton bound (natural-number division form)**: for a finite-degree field
extension `E / F` and an `F`-subspace `D ≤ ι → E`,
`posetMinDist P (D : Set (ι → E)) ≤
  Fintype.card ι - Module.finrank F D / Module.finrank F E + 1`. -/
theorem posetMinDist_le_of_subfield_linear {ι F E : Type*} (P : PartialOrder ι) [Fintype ι]
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] (D : Submodule F (ι → E)) :
    posetMinDist P (D : Set (ι → E)) ≤
      Fintype.card ι - Module.finrank F D / Module.finrank F E + 1 := by
  have hceil := posetMinDist_le_ceil_of_subfield_linear P D
  have hr_q : (0 : ℚ) < (Module.finrank F E : ℚ) :=
    by exact_mod_cast (Module.finrank_pos (R := F) (M := E))
  have hdiv_le_ceil : Module.finrank F D / Module.finrank F E ≤
      Nat.ceil ((Module.finrank F D : ℚ) / Module.finrank F E) := by
    have h1 : ((Module.finrank F D / Module.finrank F E : ℕ) : ℚ) ≤
        (Module.finrank F D : ℚ) / Module.finrank F E := by
      rw [le_div_iff₀ hr_q]
      exact_mod_cast Nat.div_mul_le_self (Module.finrank F D) (Module.finrank F E)
    exact_mod_cast h1.trans (Nat.le_ceil _)
  omega

/-- **Hyun–Kim poset existence theorem (with prescribed subcode-complement witness)**: for any
strict inclusion `C₀ < C` of finite linear codes, there exist a partial order `P` on `ι` and a
codeword `w ∈ C \ C₀` such that `C` is an MDS poset code with respect to `P` and
`posetWeight P w = Fintype.card ι - Module.finrank F C + 1`. -/
theorem exists_partialOrder_isMDSPosetCode_and_mem_sdiff {ι F : Type*} [Fintype ι]
    [Field F] [Finite F] {C₀ C : TauCeti.LinearCode F ι} (hlt : C₀ < C) :
    ∃ P : PartialOrder ι,
      IsMDSPosetCode ι P F (C : Set (ι → F)) ∧
        ∃ w ∈ (C : Set (ι → F)) \ C₀,
          posetWeight P w = Fintype.card ι - Module.finrank F C + 1 := by
  classical
  let _ := Fintype.ofFinite F; obtain ⟨s, hs_fin, hs⟩ := TauCeti.exists_isInformationSet C
  let _ := hs_fin.fintype; have hC_ne : C ≠ ⊥ := ne_bot_of_gt hlt
  let u : s → (ι → F) := fun i ↦ (hs.equiv.symm (Pi.single i 1) : ι → F)
  have hu_mem : ∀ i : s, u i ∈ C := fun i ↦ (hs.equiv.symm (Pi.single i 1)).2
  have hex_i₀ : ∃ i₀ : s, u i₀ ∉ C₀ := by
    by_contra! hall; apply hlt.not_ge; intro x hx; let y : s → F := hs.equiv ⟨x, hx⟩
    have hy_sum : y = ∑ i : s, y i • Pi.single i (1 : F) := by ext j; simp [Pi.single_apply]
    have hx_eq : x = ∑ i : s, y i • u i := by
      have h1 := congrArg (fun z : s → F ↦ (hs.equiv.symm z : ι → F)) hy_sum
      dsimp only [y] at h1; rw [LinearEquiv.symm_apply_apply, map_sum] at h1
      simp only [map_smul, Submodule.coe_sum, SetLike.val_smul] at h1; exact h1
    rw [hx_eq]; exact C₀.sum_mem fun i _ ↦ C₀.smul_mem (y i) (hall i)
  obtain ⟨i₀, hi₀_not⟩ := hex_i₀; let s' : Set ι := s \ {i₀.1}
  let _ := Fintype.ofFinite (↥(s : Set ι)ᶜ); let _ := Fintype.ofFinite s'
  let e₁ := Fintype.equivFin ↥(s : Set ι)ᶜ; let e₂ := Fintype.equivFin s'
  let m₁ : ℕ := Fintype.card ↥(s : Set ι)ᶜ
  let f : ι → ℕ := fun x ↦
    if hx : x ∈ s then if hxi : x = i₀.1 then m₁ else m₁ + 1 + (e₂ ⟨x, hx, hxi⟩ : ℕ)
    else (e₁ ⟨x, hx⟩ : ℕ)
  have hf_lt : ∀ {x : ι} (hx : x ∉ s), f x < m₁ := fun {x} hx ↦ by
    simp only [f, hx, ↓reduceDIte]; exact (e₁ ⟨x, hx⟩).isLt
  have hf_eq : f i₀.1 = m₁ := by simp [f, i₀.2]
  have hf_gt : ∀ {x : ι} (hx : x ∈ s) (hxi : x ≠ i₀.1), m₁ < f x := fun {x} hx hxi ↦ by
    simp only [f, hx, ↓reduceDIte, hxi]; omega
  have hf_ge : ∀ {x : ι}, x ∈ s → m₁ ≤ f x := fun {x} hx ↦ by
    by_cases hxi : x = i₀.1 <;> [rw [hxi, hf_eq]; exact (hf_gt hx hxi).le]
  have hf_inj : Function.Injective f := by
    intro x y hxy; by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · by_cases hxi : x = i₀.1 <;> by_cases hyi : y = i₀.1
      · exact hxi.trans hyi.symm
      · exfalso; have h1 : f x = m₁ := hxi ▸ hf_eq; have h2 := hf_gt hy hyi; omega
      · exfalso; have h1 := hf_gt hx hxi; have h2 : f y = m₁ := hyi ▸ hf_eq; omega
      · simp only [f, hx, ↓reduceDIte, hxi, hy, hyi, add_right_inj, Fin.val_inj] at hxy
        exact congrArg Subtype.val (e₂.injective hxy)
    · exfalso; have h1 := hf_ge hx; have h2 := hf_lt hy; omega
    · exfalso; have h1 := hf_lt hx; have h2 := hf_ge hy; omega
    · simp only [f, hx, ↓reduceDIte, hy, Fin.val_inj] at hxy
      exact congrArg Subtype.val (e₁.injective hxy)
  let P : PartialOrder ι := PartialOrder.lift f hf_inj
  have hcompl_card : Nat.card ↥(s : Set ι)ᶜ = Fintype.card ι - Module.finrank F C := by
    rw [Nat.card_coe_set_eq]; have hsum := Set.ncard_add_ncard_compl (s : Set ι)
    rw [@Nat.card_eq_fintype_card ι, hs.ncard_eq_finrank] at hsum; omega
  have hcard_insert : ∀ i : s,
      Nat.card (insert i.1 (s : Set ι)ᶜ : Set ι) = Fintype.card ι - Module.finrank F C + 1 :=
    fun i ↦ by rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem
      (Set.notMem_compl_iff.mpr i.2), ← Nat.card_coe_set_eq, hcompl_card]
  have hwt_w : posetWeight P (u i₀) = Fintype.card ι - Module.finrank F C + 1 := by
    have hsupp_sub : Function.support (u i₀) ⊆ insert i₀.1 (s : Set ι)ᶜ := by
      intro x hx; by_cases hxs : x ∈ s
      · by_cases hxi : x = i₀.1
        · exact Or.inl hxi
        · have hval := hs.equiv_symm_apply (Pi.single i₀ (1 : F)) ⟨x, hxs⟩
          rw [Pi.single_eq_of_ne (fun h ↦ hxi (congrArg Subtype.val h))] at hval
          exact absurd hval hx
      · exact Or.inr hxs
    have hps_eq : (posetSupport P (u i₀) : Set ι) = insert i₀.1 (s : Set ι)ᶜ := by
      ext x; rw [SetLike.mem_coe, mem_posetSupport_iff]; constructor
      · rintro ⟨j, hj, hxj⟩; change f x ≤ f j at hxj
        have hj_le : f j ≤ m₁ := by
          rcases hsupp_sub hj with rfl | hjC <;> [exact hf_eq.le; exact (hf_lt hjC).le]
        by_cases hxs : x ∈ s
        · by_cases hxi : x = i₀.1
          · exact Or.inl hxi
          · exfalso; have hgt := hf_gt hxs hxi; omega
        · exact Or.inr hxs
      · intro hx; refine ⟨i₀.1, ?_, ?_⟩
        · change (hs.equiv.symm (Pi.single i₀ (1 : F)) : ι → F) i₀ ≠ 0
          rw [hs.equiv_symm_apply, Pi.single_eq_same]; exact one_ne_zero
        · change f x ≤ f i₀.1; rw [hf_eq]
          rcases hx with rfl | hxC <;> [exact hf_eq.le; exact (hf_lt hxC).le]
    rw [posetWeight_def]; change Nat.card (posetSupport P (u i₀) : Set ι) = _
    rw [Nat.card_coe_set_eq, hps_eq, ← Nat.card_coe_set_eq]; exact hcard_insert i₀
  have hwt_ge : ∀ v ∈ C, v ≠ 0 → Fintype.card ι - Module.finrank F C + 1 ≤ posetWeight P v := by
    intro v hv hv0
    have hex_j : ∃ j : s, v j.1 ≠ 0 := by
      by_contra! hall
      exact hv0 (congrArg Subtype.val (hs.injective (funext hall) : (⟨v, hv⟩ : C) = 0))
    obtain ⟨j, hj⟩ := hex_j
    have hsub : insert j.1 (s : Set ι)ᶜ ⊆ (posetSupport P v : Set ι) := by
      intro x hx; rw [SetLike.mem_coe, mem_posetSupport_iff]; refine ⟨j.1, hj, ?_⟩
      change f x ≤ f j.1
      rcases hx with rfl | hxC <;> [exact le_rfl; exact (hf_lt hxC).le.trans (hf_ge j.2)]
    have hle : Nat.card (insert j.1 (s : Set ι)ᶜ : Set ι) ≤ posetWeight P v := by
      rw [posetWeight_def]
      exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    rwa [hcard_insert j] at hle
  have hC_sub : C.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hC_ne (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp h x)
  have hd_le : posetMinDist P (C : Set (ι → F)) ≤ Fintype.card ι - Module.finrank F C + 1 :=
    (posetMinDist_le P (hu_mem i₀) C.zero_mem (fun h ↦ hi₀_not (h ▸ C₀.zero_mem))).trans
      (by simpa [posetDist_def] using hwt_w.le)
  have hd_eq := le_antisymm hd_le ((le_posetMinDist_addSubgroup_iff P hC_sub).mpr hwt_ge)
  have hfin_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hC_card : Nat.card (C : Set (ι → F)) = (Nat.card F) ^ (Module.finrank F C) := by
    change Nat.card C = (Nat.card F) ^ (Module.finrank F C)
    rw [@Nat.card_eq_fintype_card C, @Nat.card_eq_fintype_card F,
      Module.card_eq_pow_finrank (K := F)]
  refine ⟨P, ⟨⟨0, C.zero_mem⟩, ?_⟩, u i₀, ⟨hu_mem i₀, hi₀_not⟩, hwt_w⟩
  rw [hd_eq, hC_card]; congr 1; omega

/-- **Hyun–Kim poset existence theorem**: for every finite linear code `C : TauCeti.LinearCode F ι`,
there exists a partial order `P` on `ι` such that `C` is an MDS poset code with respect to `P`. -/
theorem exists_partialOrder_isMDSPosetCode_of_linearCode {ι F : Type*} [Fintype ι]
    [Field F] [Finite F] (C : TauCeti.LinearCode F ι) :
    ∃ P : PartialOrder ι, IsMDSPosetCode ι P F (C : Set (ι → F)) := by
  by_cases hC : C = ⊥
  · subst hC; refine ⟨discreteOrder ι, ?_⟩
    have hset : ((⊥ : TauCeti.LinearCode F ι) : Set (ι → F)) = {0} := by ext x; simp
    rw [hset]; exact isMDSPosetCode_singleton_zero ι (discreteOrder ι) F
  · obtain ⟨P, hMDS, _⟩ :=
      exists_partialOrder_isMDSPosetCode_and_mem_sdiff (bot_lt_iff_ne_bot.mpr hC)
    exact ⟨P, hMDS⟩

end MinimumPosetDistance

/-! ### Concrete Positive and Negative Witnesses on `Fin 3` over `ZMod 2` and `ZMod 3` -/

section Witnesses

private lemma posetWeight_fin3_univ {A : Type*} [Zero A] (x : Fin 3 → A) (hx : x 2 ≠ 0) :
    posetWeight (inferInstance : PartialOrder (Fin 3)) x = 3 := by
  have hps : (posetSupport (inferInstance : PartialOrder (Fin 3)) x : Set (Fin 3)) = Set.univ := by
    ext i; simp only [SetLike.mem_coe, mem_posetSupport_iff, Set.mem_univ, iff_true]
    refine ⟨2, hx, ?_⟩; fin_cases i <;> decide
  change Nat.card (posetSupport (inferInstance : PartialOrder (Fin 3)) x : Set (Fin 3)) = 3
  rw [Nat.card_coe_set_eq, hps, Set.ncard_univ, Nat.card_fin]

private lemma posetWeight_fin3_zero_coord {A : Type*} [Zero A] (x : Fin 3 → A)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 = 0) (hx2 : x 2 = 0) :
    posetWeight (inferInstance : PartialOrder (Fin 3)) x = 1 := by
  have hps : (posetSupport (inferInstance : PartialOrder (Fin 3)) x : Set (Fin 3)) = {0} := by
    ext i; rw [SetLike.mem_coe, mem_posetSupport_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨j, hj, hij⟩
      fin_cases j <;> [exact Fin.le_zero_iff.mp hij; exact absurd hx1 hj; exact absurd hx2 hj]
    · rintro rfl; exact ⟨0, hx0, le_rfl⟩
  change Nat.card (posetSupport (inferInstance : PartialOrder (Fin 3)) x : Set (Fin 3)) = 1
  rw [Nat.card_coe_set_eq, hps, Set.ncard_singleton]

private lemma posetWeight_fin3_pair_le {A : Type*} [Zero A] (x : Fin 3 → A)
    (hx : x 1 ≠ 0 ∨ x 2 ≠ 0) : 2 ≤ posetWeight (inferInstance : PartialOrder (Fin 3)) x := by
  have hsub : ({0, 1} : Set (Fin 3)) ⊆
      (posetSupport (inferInstance : PartialOrder (Fin 3)) x : Set (Fin 3)) := by
    intro i hi; rw [SetLike.mem_coe, mem_posetSupport_iff]
    rcases hi with rfl | rfl <;> rcases hx with h1 | h2
    · exact ⟨1, h1, by decide⟩
    · exact ⟨2, h2, by decide⟩
    · exact ⟨1, h1, le_rfl⟩
    · exact ⟨2, h2, by decide⟩
  have hdisj : Disjoint ({0} : Set (Fin 3)) {1} := by simp
  have hcard2 : Nat.card ({0, 1} : Set (Fin 3)) = 2 := by
    rw [Nat.card_coe_set_eq, Set.insert_eq, Set.ncard_union_eq hdisj,
      Set.ncard_singleton, Set.ncard_singleton]
  rw [← hcard2, posetWeight_def]
  exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)

/-- Generator `(0, 1, 1)` of the `[3, 1, 2]` Hamming code over `ZMod 2`. -/
def witnessGenVec : Fin 3 → ZMod 2 := ![0, 1, 1]

/-- Linear code over `ZMod 2` spanned by `(0, 1, 1)`. -/
def witnessMDSCode : TauCeti.LinearCode (ZMod 2) (Fin 3) :=
  Submodule.span (ZMod 2) {witnessGenVec}

/-- Linear code over `ZMod 2` spanned by `(1, 0, 0)`. -/
def witnessNonMDSCode : TauCeti.LinearCode (ZMod 2) (Fin 3) :=
  Submodule.span (ZMod 2) {(![1, 0, 0] : Fin 3 → ZMod 2)}

/-- Positive MDS poset code witness on `Fin 3 → ZMod 2`: the `[3, 1, 2]` Hamming code generated
by `(0, 1, 1)` is NOT Hamming-MDS, yet under the standard chain order on `Fin 3` it has
`posetMinDist = 3` and is an MDS poset code. -/
theorem isMDSPosetCode_witnessMDSCode_fin_three :
    IsMDSPosetCode (Fin 3) (inferInstance : PartialOrder (Fin 3)) (ZMod 2)
      (witnessMDSCode : Set (Fin 3 → ZMod 2)) := by
  let P : PartialOrder (Fin 3) := inferInstance; have hne0 : witnessGenVec ≠ 0 := by decide
  have hmem : witnessGenVec ∈ witnessMDSCode := Submodule.subset_span (Set.mem_singleton _)
  have hC_ne : witnessMDSCode.toAddSubgroup ≠ ⊥ := fun hbot ↦
    hne0 (AddSubgroup.mem_bot.mp (hbot ▸ (hmem : witnessGenVec ∈ witnessMDSCode.toAddSubgroup)))
  have hwt : posetWeight P witnessGenVec = 3 := posetWeight_fin3_univ witnessGenVec (by decide)
  have hd : posetMinDist P (witnessMDSCode : Set (Fin 3 → ZMod 2)) = 3 := by
    refine le_antisymm ((posetMinDist_le P hmem witnessMDSCode.zero_mem hne0).trans
      (by simpa [posetDist_def] using hwt.le)) ?_
    change 3 ≤ posetMinDist P (witnessMDSCode.toAddSubgroup : Set (Fin 3 → ZMod 2))
    rw [le_posetMinDist_addSubgroup_iff P hC_ne]; intro u hu hu0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rcases eq_or_ne c 0 with rfl | hc0
    · simp at hu0
    · rw [(by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) c hc0, one_smul, hwt]
  have hcard : Nat.card (witnessMDSCode : Set (Fin 3 → ZMod 2)) = 2 := by
    let _ := Fintype.ofFinite witnessMDSCode; change Nat.card witnessMDSCode = 2
    rw [@Nat.card_eq_fintype_card witnessMDSCode, Module.card_eq_pow_finrank (K := ZMod 2)]
    change Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {witnessGenVec}) = 2
    rw [finrank_span_singleton hne0, ZMod.card 2, pow_one]
  rw [isMDSPosetCode_def, hd, hcard, Nat.card_zmod, Fintype.card_fin]
  exact ⟨⟨0, witnessMDSCode.zero_mem⟩, rfl⟩

/-- Negative witness on `Fin 3 → ZMod 2`: the `[3, 1, 1]` code spanned by `(1, 0, 0)` has
`posetMinDist = 1` under the chain order on `Fin 3` and is not an MDS poset code. -/
theorem not_isMDSPosetCode_witnessNonMDSCode_fin_three :
    ¬ IsMDSPosetCode (Fin 3) (inferInstance : PartialOrder (Fin 3)) (ZMod 2)
      (witnessNonMDSCode : Set (Fin 3 → ZMod 2)) := by
  let P : PartialOrder (Fin 3) := inferInstance; rintro ⟨_, hcard⟩
  let v : Fin 3 → ZMod 2 := ![1, 0, 0]; have hv0 : v ≠ 0 := by decide
  have hv_mem : v ∈ witnessNonMDSCode := Submodule.subset_span (Set.mem_singleton _)
  have hwt : posetWeight P v = 1 := posetWeight_fin3_zero_coord v (by decide) rfl rfl
  have hd_le : posetMinDist P (witnessNonMDSCode : Set (Fin 3 → ZMod 2)) ≤ 1 :=
    (posetMinDist_le P hv_mem witnessNonMDSCode.zero_mem hv0).trans
      (by simpa [posetDist_def] using hwt.le)
  have hd_pos := posetMinDist_pos_of_nonempty P ⟨0, witnessNonMDSCode.zero_mem⟩
  have hd : posetMinDist P (witnessNonMDSCode : Set (Fin 3 → ZMod 2)) = 1 := by omega
  have hcard2 : Nat.card (witnessNonMDSCode : Set (Fin 3 → ZMod 2)) = 2 := by
    let _ := Fintype.ofFinite witnessNonMDSCode; change Nat.card witnessNonMDSCode = 2
    rw [@Nat.card_eq_fintype_card witnessNonMDSCode, Module.card_eq_pow_finrank (K := ZMod 2)]
    change Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) = 2
    rw [finrank_span_singleton hv0, ZMod.card 2, pow_one]
  rw [hd, hcard2, Nat.card_zmod, Fintype.card_fin] at hcard; norm_num at hcard

/-- Ambient subgroup `{x : Fin 3 → ZMod 2 | x 1 = 0}` for the index-2 sharpness witness. -/
def sharpSubgroupD : AddSubgroup (Fin 3 → ZMod 2) where
  carrier := {x | x 1 = 0}; zero_mem' := rfl
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; rw [ha, hb, add_zero]
  neg_mem' ha := by simp only [Set.mem_ofPred_eq, Pi.neg_apply] at ha ⊢; rw [ha, neg_zero]

/-- Subcode `{x : Fin 3 → ZMod 2 | x 0 = 0 ∧ x 1 = 0}` of `sharpSubgroupD` of index `2`. -/
def sharpSubgroupC : AddSubgroup (Fin 3 → ZMod 2) where
  carrier := {x | x 0 = 0 ∧ x 1 = 0}; zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := by simp [Pi.add_apply, ha.1, hb.1, ha.2, hb.2]
  neg_mem' ha := by simp [Pi.neg_apply, ha.1, ha.2]

/-- Sharpness counterexample at index `[D : C] = 2` on `Fin 3 → ZMod 2` under the chain order:
`C ≤ D` has `Nat.card (D ⧸ C.addSubgroupOf D) = 2`, while
`posetMinDist P (D \ C) = 3 ≠ 1 = posetMinDist P D`. -/
theorem quotient_sdiff_sharpness_witness_fin_three :
    sharpSubgroupC ≤ sharpSubgroupD ∧
      Nat.card (sharpSubgroupD ⧸ sharpSubgroupC.addSubgroupOf sharpSubgroupD) = 2 ∧
      posetMinDist (inferInstance : PartialOrder (Fin 3))
        ((sharpSubgroupD : Set (Fin 3 → ZMod 2)) \ sharpSubgroupC) = 3 ∧
      posetMinDist (inferInstance : PartialOrder (Fin 3))
        (sharpSubgroupD : Set (Fin 3 → ZMod 2)) = 1 ∧
      posetMinDist (inferInstance : PartialOrder (Fin 3))
        ((sharpSubgroupD : Set (Fin 3 → ZMod 2)) \ sharpSubgroupC) ≠
        posetMinDist (inferInstance : PartialOrder (Fin 3))
          (sharpSubgroupD : Set (Fin 3 → ZMod 2)) := by
  let P : PartialOrder (Fin 3) := inferInstance
  have hCD : sharpSubgroupC ≤ sharpSubgroupD := fun _ hx ↦ hx.2
  let eQ : (sharpSubgroupD ⧸ sharpSubgroupC.addSubgroupOf sharpSubgroupD) ≃ ZMod 2 :=
    { toFun := QuotientAddGroup.lift (sharpSubgroupC.addSubgroupOf sharpSubgroupD)
        { toFun := fun x ↦ x.1 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        (fun _ hx ↦ hx.1)
      invFun := fun a ↦ QuotientAddGroup.mk ⟨![a, 0, 0], rfl⟩
      left_inv := fun q ↦ by
        induction q using QuotientAddGroup.induction_on with
        | H x =>
          change QuotientAddGroup.mk ⟨![x.1 0, 0, 0], rfl⟩ = QuotientAddGroup.mk x
          rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]; refine ⟨?_, ?_⟩
          · change (-![x.1 0, 0, 0] + x.1) 0 = 0
            rw [Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero]
            exact (by decide : ∀ a : ZMod 2, -a + a = 0) (x.1 0)
          · change (-![x.1 0, 0, 0] + x.1) 1 = 0; simp [show x.1 1 = 0 from x.2]
      right_inv := fun _ ↦ rfl }
  have hQ_card : Nat.card (sharpSubgroupD ⧸ sharpSubgroupC.addSubgroupOf sharpSubgroupD) = 2 := by
    rw [Nat.card_congr eQ, Nat.card_zmod]
  let u₀ : Fin 3 → ZMod 2 := ![1, 0, 0]; have hu₀D : u₀ ∈ sharpSubgroupD := rfl
  have hu₀0 : u₀ ≠ 0 := by decide
  have hwt_u₀ : posetWeight P u₀ = 1 := posetWeight_fin3_zero_coord u₀ (by decide) rfl rfl
  have hdD : posetMinDist P (sharpSubgroupD : Set (Fin 3 → ZMod 2)) = 1 := by
    have hle : posetMinDist P (sharpSubgroupD : Set (Fin 3 → ZMod 2)) ≤ 1 :=
      (posetMinDist_le P hu₀D sharpSubgroupD.zero_mem hu₀0).trans
        (by simpa [posetDist_def] using hwt_u₀.le)
    have hpos := posetMinDist_pos_of_nonempty P ⟨0, sharpSubgroupD.zero_mem⟩; omega
  let u₁ : Fin 3 → ZMod 2 := ![1, 0, 1]; have hne_u : u₁ ≠ u₀ := by decide
  have hu₀_sdiff : u₀ ∈ (sharpSubgroupD : Set (Fin 3 → ZMod 2)) \ sharpSubgroupC :=
    ⟨hu₀D, fun h ↦ absurd h.1 (by decide)⟩
  have hu₁_sdiff : u₁ ∈ (sharpSubgroupD : Set (Fin 3 → ZMod 2)) \ sharpSubgroupC :=
    ⟨rfl, fun h ↦ absurd h.1 (by decide)⟩
  have hsdiff_nt : ((sharpSubgroupD : Set (Fin 3 → ZMod 2)) \ sharpSubgroupC).Nontrivial :=
    ⟨u₁, hu₁_sdiff, u₀, hu₀_sdiff, hne_u⟩
  have hd_sdiff :
      posetMinDist P ((sharpSubgroupD : Set (Fin 3 → ZMod 2)) \ sharpSubgroupC) = 3 := by
    refine le_antisymm ((posetMinDist_le P hu₁_sdiff hu₀_sdiff hne_u).trans
      (by simpa [posetDist_def] using (posetWeight_fin3_univ (u₁ - u₀) (by decide)).le)) ?_
    rw [le_posetMinDist_iff P hsdiff_nt]; rintro x ⟨hxD, hxC⟩ y ⟨hyD, hyC⟩ hxy
    have hne0_eq1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hx0 : x 0 = 1 := hne0_eq1 (x 0) fun h ↦ hxC ⟨h, hxD⟩
    have hy0 : y 0 = 1 := hne0_eq1 (y 0) fun h ↦ hyC ⟨h, hyD⟩
    have h2 : x 2 ≠ y 2 := fun h2eq ↦ hxy (by
      ext i; fin_cases i <;> [exact hx0.trans hy0.symm;
        exact (show x 1 = 0 from hxD).trans (show y 1 = 0 from hyD).symm; exact h2eq])
    rw [posetDist_def]; exact (posetWeight_fin3_univ (x - y) (sub_ne_zero.mpr h2)).ge
  exact ⟨hCD, hQ_card, hd_sdiff, hdD,
    fun h ↦ absurd (hd_sdiff.symm.trans (h.trans hdD)) (by decide : ¬ (3 = 1))⟩

/-- Positive quotient-complement witness on `Fin 3 → ZMod 3` under the chain order:
for `C = {x | x 0 = 0 ∧ x 1 = 0} ≤ D = {x | x 0 = 0}`, `Nat.card (D ⧸ C.addSubgroupOf D) = 3 > 2`
and `posetMinDist P (D \ C) = posetMinDist P D = 2`. -/
theorem quotient_sdiff_zmod_three_witness_fin_three :
    ∃ (C D : AddSubgroup (Fin 3 → ZMod 3)),
      C ≤ D ∧
      2 < Nat.card (D ⧸ C.addSubgroupOf D) ∧
      posetMinDist (inferInstance : PartialOrder (Fin 3)) ((D : Set (Fin 3 → ZMod 3)) \ C) =
        posetMinDist (inferInstance : PartialOrder (Fin 3)) (D : Set (Fin 3 → ZMod 3)) ∧
      posetMinDist (inferInstance : PartialOrder (Fin 3)) (D : Set (Fin 3 → ZMod 3)) = 2 := by
  let P : PartialOrder (Fin 3) := inferInstance
  let D : AddSubgroup (Fin 3 → ZMod 3) :=
    { carrier := {x | x 0 = 0}, zero_mem' := rfl
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; rw [ha, hb, add_zero]
      neg_mem' := fun ha ↦ by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply] at ha ⊢; rw [ha, neg_zero] }
  let C : AddSubgroup (Fin 3 → ZMod 3) :=
    { carrier := {x | x 0 = 0 ∧ x 1 = 0}, zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ha hb ↦ by simp [Pi.add_apply, ha.1, hb.1, ha.2, hb.2]
      neg_mem' := fun ha ↦ by simp [Pi.neg_apply, ha.1, ha.2] }
  have hCD : C ≤ D := fun _ hx ↦ hx.1
  let eQ : (D ⧸ C.addSubgroupOf D) ≃ ZMod 3 :=
    { toFun := QuotientAddGroup.lift (C.addSubgroupOf D)
        { toFun := fun x ↦ x.1 1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        (fun _ hx ↦ hx.2)
      invFun := fun a ↦ QuotientAddGroup.mk ⟨![0, a, 0], rfl⟩
      left_inv := fun q ↦ by
        induction q using QuotientAddGroup.induction_on with
        | H x =>
          change QuotientAddGroup.mk ⟨![0, x.1 1, 0], rfl⟩ = QuotientAddGroup.mk x
          rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]; refine ⟨?_, ?_⟩
          · change (-![0, x.1 1, 0] + x.1) 0 = 0
            rw [Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero, neg_zero, zero_add]; exact x.2
          · change (-![0, x.1 1, 0] + x.1) 1 = 0
            rw [Pi.add_apply, Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
              neg_add_cancel]
      right_inv := fun _ ↦ rfl }
  have hquot : 2 < Nat.card (D ⧸ C.addSubgroupOf D) := by
    rw [Nat.card_congr eQ, Nat.card_zmod]; decide
  let v : Fin 3 → ZMod 3 := ![0, 1, 0]; have hvD : v ∈ D := rfl; have hv0 : v ≠ 0 := by decide
  have hD_ne : D ≠ ⊥ := fun h ↦ hv0 (AddSubgroup.mem_bot.mp (h ▸ hvD))
  have hwt_v : posetWeight P v = 2 := by
    have hps : (posetSupport P v : Set (Fin 3)) = {0, 1} := by
      ext i; rw [SetLike.mem_coe, mem_posetSupport_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, hij⟩; fin_cases j
        · exact absurd rfl hj
        · fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd hij (by decide)]
        · exact absurd rfl hj
      · rintro (rfl | rfl) <;> [exact ⟨1, by decide, by decide⟩; exact ⟨1, by decide, le_rfl⟩]
    change Nat.card (posetSupport P v : Set (Fin 3)) = 2
    rw [Nat.card_coe_set_eq, hps, Set.insert_eq,
      Set.ncard_union_eq (by simp : Disjoint ({0} : Set (Fin 3)) {1}),
      Set.ncard_singleton, Set.ncard_singleton]
  have hdD : posetMinDist P (D : Set (Fin 3 → ZMod 3)) = 2 := by
    refine le_antisymm
      ((posetMinDist_le P hvD D.zero_mem hv0).trans (by simpa [posetDist_def] using hwt_v.le)) ?_
    rw [le_posetMinDist_addSubgroup_iff P hD_ne]; intro u hu hu0
    have hex : u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      by_contra! h; exact hu0 (by ext i; fin_cases i <;> [exact hu; exact h.1; exact h.2])
    exact posetWeight_fin3_pair_le u hex
  exact ⟨C, D, hCD, hquot, posetMinDist_sdiff_eq_of_two_lt_natCard_quotient P hCD hquot, hdD⟩

end Witnesses

end PosetCode
