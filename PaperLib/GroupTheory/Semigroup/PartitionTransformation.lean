module

public import PaperLib.GroupTheory.Semigroup.EquivalenceTransformation
public import PaperLib.GroupTheory.Semigroup.PreInverse
public import Mathlib.Topology.Order

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Partition-Preserving Transformation Monoids and Character Homomorphisms

This module develops the general semigroup theory of transformations preserving an indexed
partition `P : I → Set X` (`hP : IndexedPartition P`) on the canonical diagram-order full
transformation monoid `(Function.End X)ᵐᵒᵖ` (`(f * g).unop x = g.unop (f.unop x)`), bridging
indexed-partition formulations with `Semigroup.equivPreserving`, `Semigroup.doubleEquivPreserving`,
and `Semigroup.regDoubleEquivPreserving`:

1. **Consecutive cardinals (`Cardinal`)**:
   `Cardinal.AreConsecutive` (`CovBy κ μ ∨ CovBy μ κ`).
2. **Uniform and trivial indexed partitions (`IndexedPartition`)**:
   `IndexedPartition.IsUniform` (bridged to `Setoid.IsUniform` on `hP.setoid`),
   `IndexedPartition.IsTrivial` (bridged to `hP.setoid = ⊥ ∨ hP.setoid = ⊤`), injectivity of
   block indexing, and nonemptiness equivalence `Nonempty I ↔ Nonempty X`.
3. **Partition-preserving monoid $T(X, \mathcal{P})$, Pei's continuity theorem, and character
   homomorphism (`Semigroup`)**: `Semigroup.partitionSubmonoid P`, equality with
   `Semigroup.equivPreserving hP.setoid`, Pei's topological continuity characterization with
   respect to `TopologicalSpace.generateFrom (Set.range P)`, and Purisang–Rakbud's character
   monoid homomorphism `Semigroup.partitionCharacter hP : partitionSubmonoid P →*
   (Function.End I)ᵐᵒᵖ`.
4. **Unique block-restriction families $B(f, I)$ and unit group $S(X, \mathcal{P})$**:
   `Semigroup.blockRestriction`, unique existence of compatible block-to-block maps for elements
   of `partitionSubmonoid P`, `Semigroup.partitionUnits`, and Sarkar–Singh's characterization of
   units of $T(X, \mathcal{P})$ via bijectivity of all block restrictions and of the character.
5. **Bijective-character, range-intersecting, and double-direction submonoids**:
   `Semigroup.bijectiveCharacterSubmonoid` ($\mathcal{B}(X, \mathcal{P})$),
   `Semigroup.charPerm`, `Semigroup.bijectiveBlockRestriction`, `Semigroup.mkBijectiveCharacter`,
   `Semigroup.rangeIntersectingSubmonoid` ($\Sigma(X, \mathcal{P})$), and
   `Semigroup.doubleDirectionSubmonoid` ($T_{E^*}(X)$), together with bridges to
   `doubleEquivPreserving` and `regDoubleEquivPreserving`, specializations on single-block,
   singleton-block, and finite-index partitions, and strict separation on $\mathbb{N}$.

## Main declarations

- `Cardinal.AreConsecutive`, `Cardinal.areConsecutive_natCast_succ`,
  `Cardinal.areConsecutive_one_two`, `Cardinal.AreConsecutive.eq_or_eq_of_le_of_le`.
- `IndexedPartition.IsUniform`, `IndexedPartition.isUniform_iff_setoid_isUniform`,
  `IndexedPartition.IsTrivial`, `IndexedPartition.isTrivial_iff_setoid_eq_bot_or_top`,
  `IndexedPartition.injective`, `IndexedPartition.nonempty_iff`.
- `Semigroup.PreservesPartition`, `Semigroup.partitionSubmonoid`,
  `Semigroup.mem_partitionSubmonoid_iff_setoid`, `Semigroup.partitionSubmonoid_eq_equivPreserving`,
  `Semigroup.mem_partitionSubmonoid_iff_continuous`, `Semigroup.partitionCharacter`,
  `Semigroup.image_block_subset_partitionCharacter`,
  `Semigroup.partitionCharacter_unop_apply_eq_iff`,
  `Semigroup.index_unop_apply_eq_partitionCharacter`, `Semigroup.partitionCharacter_mul`.
- `Semigroup.blockRestriction`, `Semigroup.existsUnique_blockFamily_iff_mem_partitionSubmonoid`,
  `Semigroup.partitionUnits`, `Semigroup.isUnit_partitionSubmonoid_iff`,
  `Semigroup.isUnit_partitionSubmonoid_iff_bijective`.
- `Semigroup.bijectiveCharacterSubmonoid`, `Semigroup.toPartitionSubmonoid`, `Semigroup.charPerm`,
  `Semigroup.bijectiveBlockRestriction`, `Semigroup.mkBijectiveCharacter`,
  `Semigroup.rangeIntersectingSubmonoid`, `Semigroup.doubleDirectionSubmonoid`,
  `Semigroup.mem_doubleDirectionSubmonoid_iff_mem_doubleEquivPreserving`,
  `Semigroup.mem_bijectiveCharacterSubmonoid_iff_mem_regDoubleEquivPreserving`,
  `Semigroup.bijectiveCharacterSubmonoid_eq_rangeIntersecting_inf_doubleDirection`,
  `Semigroup.bijectiveCharacterSubmonoid_eq_top_of_subsingleton`,
  `Semigroup.mem_bijectiveCharacterSubmonoid_iff_bijective_of_subsingleton_blocks`,
  `Semigroup.bijectiveCharacterSubmonoid_eq_rangeIntersectingSubmonoid_of_finite`,
  `Semigroup.bijectiveCharacterSubmonoid_eq_doubleDirectionSubmonoid_of_finite`,
  `Semigroup.natSingletonPartition`,
  `Semigroup.rangeIntersecting_and_doubleDirection_strict_natSingletonPartition`.
-/

public section

universe u v

/-! ### 1. Consecutive Cardinals -/

namespace Cardinal

/-- Two cardinals `κ` and `μ` are *consecutive* if one covers the other in the cardinal order
(`CovBy κ μ ∨ CovBy μ κ`). -/
def AreConsecutive (κ μ : Cardinal.{u}) : Prop :=
  CovBy κ μ ∨ CovBy μ κ

/-- Definitional unfolding of `Cardinal.AreConsecutive`. -/
lemma areConsecutive_def (κ μ : Cardinal.{u}) :
    AreConsecutive κ μ = (CovBy κ μ ∨ CovBy μ κ) := by
  rfl

/-- Simp characterization of `Cardinal.AreConsecutive`. -/
@[simp, grind =]
theorem areConsecutive_iff {κ μ : Cardinal.{u}} :
    AreConsecutive κ μ ↔ CovBy κ μ ∨ CovBy μ κ := by
  rfl

/-- Symmetry of `Cardinal.AreConsecutive`. -/
@[symm]
theorem AreConsecutive.symm {κ μ : Cardinal.{u}} (h : AreConsecutive κ μ) :
    AreConsecutive μ κ :=
  Or.symm h

/-- Commutativity of `Cardinal.AreConsecutive`. -/
theorem areConsecutive_comm {κ μ : Cardinal.{u}} :
    AreConsecutive κ μ ↔ AreConsecutive μ κ :=
  ⟨AreConsecutive.symm, AreConsecutive.symm⟩

/-- Adjacent finite cardinals `n` and `n + 1` are consecutive. -/
theorem areConsecutive_natCast_succ (n : ℕ) :
    AreConsecutive (n : Cardinal.{u}) ((n + 1 : ℕ) : Cardinal.{u}) := by
  refine Or.inl ⟨Nat.cast_lt.mpr (Nat.lt_succ_self n), fun c hnc hcn1 ↦ ?_⟩
  rw [Nat.cast_add, Nat.cast_one, Cardinal.lt_natCast_add_one_iff] at hcn1
  exact (not_le_of_gt hnc) hcn1

/-- The cardinals `1` and `2` are consecutive. -/
theorem areConsecutive_one_two : AreConsecutive (1 : Cardinal.{u}) 2 := by
  simpa using areConsecutive_natCast_succ 1

/-- Any cardinal lying inclusively between two consecutive cardinals `κ` and `μ` equals `κ` or
`μ`. -/
theorem AreConsecutive.eq_or_eq_of_le_of_le {κ μ ν : Cardinal.{u}}
    (h : AreConsecutive κ μ) (hlo : min κ μ ≤ ν) (hhi : ν ≤ max κ μ) :
    ν = κ ∨ ν = μ := by
  rcases h with hcov | hcov
  · rw [min_eq_left hcov.le] at hlo
    rw [max_eq_right hcov.le] at hhi
    exact hcov.wcovBy.eq_or_eq hlo hhi
  · rw [min_eq_right hcov.le] at hlo
    rw [max_eq_left hcov.le] at hhi
    exact (hcov.wcovBy.eq_or_eq hlo hhi).symm

end Cardinal

/-! ### 2. Uniform and Trivial Indexed Partitions -/

namespace IndexedPartition

section UniformAndTrivial

variable {I : Type v} {X : Type u}

/-- An indexed family of blocks `P : I → Set X` is *uniform* if all blocks have equal
cardinality. -/
def IsUniform (P : I → Set X) : Prop :=
  ∀ i j : I, Cardinal.mk ↥(P i) = Cardinal.mk ↥(P j)

/-- Definitional unfolding of `IndexedPartition.IsUniform`. -/
lemma isUniform_def (P : I → Set X) :
    IsUniform P = ∀ i j : I, Cardinal.mk ↥(P i) = Cardinal.mk ↥(P j) := by
  rfl

/-- Simp characterization of `IndexedPartition.IsUniform`. -/
@[simp, grind =]
theorem isUniform_iff {P : I → Set X} :
    IsUniform P ↔ ∀ i j : I, Cardinal.mk ↥(P i) = Cardinal.mk ↥(P j) := by
  rfl

/-- For an indexed partition `hP`, `IndexedPartition.IsUniform P` agrees with `Setoid.IsUniform` on
`hP.setoid`. -/
theorem isUniform_iff_setoid_isUniform {P : I → Set X} (hP : IndexedPartition P) :
    IsUniform P ↔ hP.setoid.IsUniform := by
  have hcl : ∀ w : X, {z : X | hP.setoid z w} = P (hP.index w) := fun w ↦ by
    ext z
    change hP.index z = hP.index w ↔ z ∈ P (hP.index w)
    exact hP.mem_iff_index_eq.symm
  rw [isUniform_iff, Setoid.isUniform_iff_cardinal_eq]
  constructor
  · rintro hunif _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [hcl x, hcl y]
    exact hunif (hP.index x) (hP.index y)
  · intro hunif i j
    have hi : P i ∈ hP.setoid.classes := ⟨hP.some i, by rw [hcl, hP.index_some]⟩
    have hj : P j ∈ hP.setoid.classes := ⟨hP.some j, by rw [hcl, hP.index_some]⟩
    exact hunif hi hj

/-- An indexed family of blocks `P : I → Set X` is *trivial* if either every block has at most one
element or the index type `I` has at most one element. -/
def IsTrivial (P : I → Set X) : Prop :=
  (∀ i : I, (P i).Subsingleton) ∨ Subsingleton I

/-- Definitional unfolding of `IndexedPartition.IsTrivial`. -/
lemma isTrivial_def (P : I → Set X) :
    IsTrivial P = ((∀ i : I, (P i).Subsingleton) ∨ Subsingleton I) := by
  rfl

/-- Simp characterization of `IndexedPartition.IsTrivial`. -/
@[simp, grind =]
theorem isTrivial_iff {P : I → Set X} :
    IsTrivial P ↔ (∀ i : I, (P i).Subsingleton) ∨ Subsingleton I := by
  rfl

/-- For an indexed partition `hP`, `IndexedPartition.IsTrivial P` holds iff `hP.setoid` is either
the discrete relation `⊥` or the universal relation `⊤`. -/
theorem isTrivial_iff_setoid_eq_bot_or_top {P : I → Set X} (hP : IndexedPartition P) :
    IsTrivial P ↔ hP.setoid = ⊥ ∨ hP.setoid = ⊤ := by
  rw [isTrivial_iff]
  constructor
  · rintro (hsing | hsub)
    · left
      ext x y
      refine ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ rfl⟩
      exact hsing (hP.index y) (hP.mem_iff_index_eq.mpr hxy) (hP.mem_index y)
    · right
      ext x y
      exact ⟨fun _ ↦ trivial, fun _ ↦ hsub.elim (hP.index x) (hP.index y)⟩
  · rintro (hbot | htop)
    · left
      intro i x hx y hy
      have hxy : hP.setoid x y :=
        (hP.mem_iff_index_eq.mp hx).trans (hP.mem_iff_index_eq.mp hy).symm
      rwa [hbot] at hxy
    · right
      refine ⟨fun i j ↦ ?_⟩
      have hxy : hP.setoid (hP.some i) (hP.some j) := by rw [htop]; trivial
      have hxy' : hP.index (hP.some i) = hP.index (hP.some j) := hxy
      simpa only [hP.index_some] using hxy'

/-- Every `IndexedPartition P` indexes blocks injectively. -/
theorem injective {P : I → Set X} (hP : IndexedPartition P) : Function.Injective P :=
  fun i _ hij ↦ hP.eq_of_mem (hP.some_mem i) (hij ▸ hP.some_mem i)

/-- For an indexed partition `P : I → Set X`, `I` is nonempty iff `X` is nonempty. -/
theorem nonempty_iff {P : I → Set X} (hP : IndexedPartition P) : Nonempty I ↔ Nonempty X :=
  ⟨fun ⟨i⟩ ↦ ⟨hP.some i⟩, fun ⟨x⟩ ↦ ⟨hP.index x⟩⟩

end UniformAndTrivial

end IndexedPartition

/-! ### 3. Partition-Preserving Monoid $T(X, \mathcal{P})$, Continuity, and Character Map -/

namespace Semigroup

section Helpers

private def unitEndOpOfPerm {α : Type*} (σ : Equiv.Perm α) : ((Function.End α)ᵐᵒᵖ)ˣ where
  val := MulOpposite.op (⇑σ : Function.End α)
  inv := MulOpposite.op (⇑σ.symm : Function.End α)
  val_inv := MulOpposite.unop_injective (funext σ.symm_apply_apply)
  inv_val := MulOpposite.unop_injective (funext σ.apply_symm_apply)

private def permOfUnitEndOp {α : Type*} (u : ((Function.End α)ᵐᵒᵖ)ˣ) : Equiv.Perm α where
  toFun := u.val.unop
  invFun := u.inv.unop
  left_inv x := congrFun (congrArg MulOpposite.unop u.val_inv) x
  right_inv x := congrFun (congrArg MulOpposite.unop u.inv_val) x

private lemma isUnit_endOp_iff_bijective_unop {α : Type*} {g : (Function.End α)ᵐᵒᵖ} :
    IsUnit g ↔ Function.Bijective g.unop :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ (permOfUnitEndOp u).bijective,
    fun hg ↦ ⟨unitEndOpOfPerm (Equiv.ofBijective g.unop hg), rfl⟩⟩

end Helpers

section PartitionSubmonoidAndCharacter

variable {I : Type v} {X : Type u}

/-- A transformation `f : (Function.End X)ᵐᵒᵖ` *preserves* the block family `P : I → Set X` if
every block `P i` is mapped into some block `P j`. -/
def PreservesPartition (P : I → Set X) (f : (Function.End X)ᵐᵒᵖ) : Prop :=
  ∀ i : I, ∃ j : I, f.unop '' P i ⊆ P j

/-- Definitional unfolding of `Semigroup.PreservesPartition`. -/
lemma preservesPartition_def (P : I → Set X) (f : (Function.End X)ᵐᵒᵖ) :
    PreservesPartition P f = ∀ i : I, ∃ j : I, f.unop '' P i ⊆ P j := by
  rfl

/-- Simp characterization of `Semigroup.PreservesPartition`. -/
@[simp, grind =]
theorem preservesPartition_iff {P : I → Set X} {f : (Function.End X)ᵐᵒᵖ} :
    PreservesPartition P f ↔ ∀ i : I, ∃ j : I, f.unop '' P i ⊆ P j := by
  rfl

/-- The submonoid $T(X, \mathcal{P}) \le \mathrm{End}(X)^{\mathrm{op}}$ of transformations
preserving `P : I → Set X`. -/
def partitionSubmonoid (P : I → Set X) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {f | PreservesPartition P f}
  one_mem' i := ⟨i, by rintro _ ⟨x, hx, rfl⟩; exact hx⟩
  mul_mem' {f g} hf hg i := by
    obtain ⟨j, hj⟩ := hf i
    obtain ⟨k, hk⟩ := hg j
    exact ⟨k, by rintro _ ⟨x, hx, rfl⟩; exact hk ⟨f.unop x, hj ⟨x, hx, rfl⟩, rfl⟩⟩

/-- Definitional unfolding of `Semigroup.partitionSubmonoid`. -/
lemma partitionSubmonoid_def (P : I → Set X) :
    (partitionSubmonoid P : Set (Function.End X)ᵐᵒᵖ) = {f | PreservesPartition P f} := by
  rfl

/-- Membership characterization for `Semigroup.partitionSubmonoid`. -/
@[simp, grind =]
theorem mem_partitionSubmonoid_iff {P : I → Set X} {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ partitionSubmonoid P ↔ PreservesPartition P f := by
  rfl

variable {P : I → Set X}

/-- For an indexed partition `hP`, a transformation preserves `P` iff it preserves the equivalence
relation `hP.setoid`. -/
theorem mem_partitionSubmonoid_iff_setoid (hP : IndexedPartition P) {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ partitionSubmonoid P ↔ ∀ x y : X, hP.setoid x y → hP.setoid (f.unop x) (f.unop y) := by
  rw [mem_partitionSubmonoid_iff, preservesPartition_iff]
  constructor
  · intro hf x y hxy
    change hP.index x = hP.index y at hxy
    obtain ⟨j, hj⟩ := hf (hP.index x)
    have hfx : f.unop x ∈ P j := hj ⟨x, hP.mem_index x, rfl⟩
    have hfy : f.unop y ∈ P j := hj ⟨y, hxy ▸ hP.mem_index y, rfl⟩
    change hP.index (f.unop x) = hP.index (f.unop y)
    rw [hP.mem_iff_index_eq.mp hfx, hP.mem_iff_index_eq.mp hfy]
  · intro h i
    refine ⟨hP.index (f.unop (hP.some i)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxi : hP.setoid x (hP.some i) :=
      (hP.mem_iff_index_eq.mp hx).trans (hP.index_some i).symm
    exact hP.mem_iff_index_eq.mpr (h x (hP.some i) hxi)

/-- For an indexed partition `hP`, `partitionSubmonoid P` coincides with
`Semigroup.equivPreserving hP.setoid`. -/
theorem partitionSubmonoid_eq_equivPreserving (hP : IndexedPartition P) :
    partitionSubmonoid P = equivPreserving hP.setoid := by
  ext f
  rw [mem_partitionSubmonoid_iff_setoid hP, mem_equivPreserving_iff]

private lemma block_subset_of_generateOpen (hP : IndexedPartition P) {U : Set X}
    (hU : TopologicalSpace.GenerateOpen (Set.range P) U) :
    ∀ x ∈ U, P (hP.index x) ⊆ U := by
  induction hU with
  | basic s hs =>
    rcases hs with ⟨i, rfl⟩
    intro x hx
    rw [hP.mem_iff_index_eq.mp hx]
  | univ => exact fun _ _ _ _ ↦ Set.mem_univ _
  | inter s t _ _ ihs iht => exact fun x hx ↦ Set.subset_inter (ihs x hx.1) (iht x hx.2)
  | sUnion S _ ihS =>
    rintro x ⟨s, hsS, hxs⟩
    exact (ihS s hsS x hxs).trans (Set.subset_sUnion_of_mem hsS)

/-- **Pei's continuity theorem** (Pei 1994, Theorem 2.8): a transformation belongs to
`partitionSubmonoid P` iff its underlying map is continuous with respect to the topology generated
by the partition blocks `Set.range P`. -/
theorem mem_partitionSubmonoid_iff_continuous (hP : IndexedPartition P)
    {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ partitionSubmonoid P ↔
      @Continuous X X (TopologicalSpace.generateFrom (Set.range P))
        (TopologicalSpace.generateFrom (Set.range P)) f.unop := by
  let τ : TopologicalSpace X := TopologicalSpace.generateFrom (Set.range P)
  let g : X → X := f.unop
  change f ∈ partitionSubmonoid P ↔ @Continuous X X τ τ g
  rw [continuous_generateFrom_iff (t := τ) (b := Set.range P) (f := g)]
  constructor
  · rintro hf _ ⟨j, rfl⟩
    have hpre : g ⁻¹' P j = ⋃ (i : I) (_ : f.unop '' P i ⊆ P j), P i := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
      constructor
      · intro hfx
        obtain ⟨k, hk⟩ := hf (hP.index x)
        have hfxk : f.unop x ∈ P k := hk ⟨x, hP.mem_index x, rfl⟩
        obtain rfl : k = j := hP.eq_of_mem hfxk hfx
        exact ⟨hP.index x, hk, hP.mem_index x⟩
      · rintro ⟨i, hi, hxi⟩
        exact hi ⟨x, hxi, rfl⟩
    rw [hpre]
    exact @isOpen_iUnion X I τ _ fun i ↦
      @isOpen_iUnion X (f.unop '' P i ⊆ P j) τ _ fun _ ↦
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨i, rfl⟩
  · intro hcont
    rw [mem_partitionSubmonoid_iff, preservesPartition_iff]
    intro i
    let j : I := hP.index (f.unop (hP.some i))
    have hopen : @IsOpen X τ (f.unop ⁻¹' P j) := hcont (P j) (Set.mem_range_self j)
    have hsome : hP.some i ∈ f.unop ⁻¹' P j := hP.mem_index (f.unop (hP.some i))
    have hsub : P i ⊆ f.unop ⁻¹' P j := by
      simpa only [hP.index_some i] using block_subset_of_generateOpen hP hopen (hP.some i) hsome
    exact ⟨j, Set.image_subset_iff.mpr hsub⟩

private lemma image_block_subset_index_some (hP : IndexedPartition P) (f : partitionSubmonoid P)
    (i : I) :
    f.1.unop '' P i ⊆ P (hP.index (f.1.unop (hP.some i))) := by
  obtain ⟨j, hj⟩ := f.2 i
  have hmem : f.1.unop (hP.some i) ∈ P j := hj ⟨hP.some i, hP.some_mem i, rfl⟩
  rwa [hP.mem_iff_index_eq.mp hmem]

/-- The *character* monoid homomorphism $\chi : T(X, \mathcal{P}) \to \mathrm{End}(I)^{\mathrm{op}}$
sending `f : partitionSubmonoid P` to `i ↦ hP.index (f.1.unop (hP.some i))`. -/
def partitionCharacter (hP : IndexedPartition P) :
    partitionSubmonoid P →* (Function.End I)ᵐᵒᵖ where
  toFun f := MulOpposite.op (fun i ↦ hP.index (f.1.unop (hP.some i)))
  map_one' := MulOpposite.unop_injective (funext hP.index_some)
  map_mul' f g := MulOpposite.unop_injective (funext fun i ↦ by
    have hfg : g.1.unop (f.1.unop (hP.some i)) ∈
        P (hP.index (g.1.unop (hP.some (hP.index (f.1.unop (hP.some i)))))) :=
      image_block_subset_index_some hP g (hP.index (f.1.unop (hP.some i)))
        ⟨f.1.unop (hP.some i), hP.mem_index _, rfl⟩
    exact hP.mem_iff_index_eq.mp hfg)

/-- Definitional unfolding of `Semigroup.partitionCharacter`. -/
lemma partitionCharacter_def (hP : IndexedPartition P) (f : partitionSubmonoid P) :
    partitionCharacter hP f = MulOpposite.op (fun i ↦ hP.index (f.1.unop (hP.some i))) := by
  rfl

/-- Pointwise evaluation of `(partitionCharacter hP f).unop`. -/
@[simp, grind =]
theorem unop_partitionCharacter_apply (hP : IndexedPartition P) (f : partitionSubmonoid P)
    (i : I) :
    (partitionCharacter hP f).unop i = hP.index (f.1.unop (hP.some i)) := by
  rfl

/-- Every `f : partitionSubmonoid P` maps `P i` into `P ((partitionCharacter hP f).unop i)`. -/
theorem image_block_subset_partitionCharacter (hP : IndexedPartition P) (f : partitionSubmonoid P)
    (i : I) :
    f.1.unop '' P i ⊆ P ((partitionCharacter hP f).unop i) :=
  image_block_subset_index_some hP f i

/-- Characterization of `(partitionCharacter hP f).unop i = j` by `f.1.unop '' P i ⊆ P j`. -/
theorem partitionCharacter_unop_apply_eq_iff (hP : IndexedPartition P) (f : partitionSubmonoid P)
    {i j : I} :
    (partitionCharacter hP f).unop i = j ↔ f.1.unop '' P i ⊆ P j := by
  refine ⟨?_, fun h ↦ hP.mem_iff_index_eq.mp (h ⟨hP.some i, hP.some_mem i, rfl⟩)⟩
  rintro rfl
  exact image_block_subset_partitionCharacter hP f i

/-- Index-commutation identity `hP.index (f.1.unop x) = (partitionCharacter hP f).unop (hP.index x)`
for `f : partitionSubmonoid P`. -/
theorem index_unop_apply_eq_partitionCharacter (hP : IndexedPartition P)
    (f : partitionSubmonoid P) (x : X) :
    hP.index (f.1.unop x) = (partitionCharacter hP f).unop (hP.index x) :=
  hP.mem_iff_index_eq.mp
    (image_block_subset_partitionCharacter hP f (hP.index x) ⟨x, hP.mem_index x, rfl⟩)

/-- Multiplicativity $\chi^{(fg)} = \chi^{(f)} \chi^{(g)}$ of `Semigroup.partitionCharacter`
(Purisang–Rakbud 2016, Lemma 2.3). -/
theorem partitionCharacter_mul (hP : IndexedPartition P) (f g : partitionSubmonoid P) :
    partitionCharacter hP (f * g) = partitionCharacter hP f * partitionCharacter hP g :=
  map_mul (partitionCharacter hP) f g

end PartitionSubmonoidAndCharacter

/-! ### 4. Unique Block-Restriction Family $B(f, I)$ and Unit Group $S(X, \mathcal{P})$ -/

section BlockFamilyAndUnits

variable {I : Type v} {X : Type u} {P : I → Set X}

/-- The canonical block restriction $f|_{P_i} : P_i \to P_{\chi^{(f)}(i)}$ of an element
`f : partitionSubmonoid P`. -/
def blockRestriction (hP : IndexedPartition P) (f : partitionSubmonoid P) (i : I) :
    ↥(P i) → ↥(P ((partitionCharacter hP f).unop i)) :=
  fun x ↦ ⟨f.1.unop x.1, image_block_subset_partitionCharacter hP f i ⟨x.1, x.2, rfl⟩⟩

/-- Definitional unfolding of `Semigroup.blockRestriction`. -/
lemma blockRestriction_def (hP : IndexedPartition P) (f : partitionSubmonoid P) (i : I) :
    blockRestriction hP f i =
      fun x ↦ ⟨f.1.unop x.1, image_block_subset_partitionCharacter hP f i ⟨x.1, x.2, rfl⟩⟩ := by
  rfl

/-- Coercion evaluation of `Semigroup.blockRestriction`. -/
@[simp, grind =]
theorem coe_blockRestriction_apply (hP : IndexedPartition P) (f : partitionSubmonoid P) (i : I)
    (x : ↥(P i)) :
    (blockRestriction hP f i x : X) = f.1.unop x.1 := by
  rfl

/-- A transformation `f : (Function.End X)ᵐᵒᵖ` preserves `P` iff there exists a unique family
`fam : (i : I) → Σ j : I, ↥(P i) → ↥(P j)` of block-to-block maps agreeing with `f.unop`
(Sarkar–Singh 2021, Lemma 5.2). -/
theorem existsUnique_blockFamily_iff_mem_partitionSubmonoid (hP : IndexedPartition P)
    (f : (Function.End X)ᵐᵒᵖ) :
    f ∈ partitionSubmonoid P ↔
      ∃! fam : (i : I) → Σ j : I, ↥(P i) → ↥(P j),
        ∀ (i : I) (x : ↥(P i)), ((fam i).2 x : X) = f.unop x.1 := by
  constructor
  · intro hf
    let fP : partitionSubmonoid P := ⟨f, hf⟩
    refine ⟨fun i ↦ ⟨(partitionCharacter hP fP).unop i, blockRestriction hP fP i⟩,
      fun _ _ ↦ rfl, ?_⟩
    have huniq : ∀ (i : I) (s : Σ j : I, ↥(P i) → ↥(P j)),
        (∀ x : ↥(P i), (s.2 x : X) = f.unop x.1) →
        s = ⟨(partitionCharacter hP fP).unop i, blockRestriction hP fP i⟩ := by
      rintro i ⟨j, g⟩ hs
      have hj : j = (partitionCharacter hP fP).unop i := by
        have hmem : f.unop (hP.some i) ∈ P j := by
          rw [← hs ⟨hP.some i, hP.some_mem i⟩]
          exact (g ⟨hP.some i, hP.some_mem i⟩).2
        exact (hP.mem_iff_index_eq.mp hmem).symm
      subst hj
      congr 1
      funext x
      exact Subtype.ext ((hs x).trans (coe_blockRestriction_apply hP fP i x).symm)
    exact fun fam hfam ↦ funext fun i ↦ huniq i (fam i) (hfam i)
  · rintro ⟨fam, hfam, -⟩
    rw [mem_partitionSubmonoid_iff, preservesPartition_iff]
    intro i
    refine ⟨(fam i).1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← hfam i ⟨x, hx⟩]
    exact ((fam i).2 ⟨x, hx⟩).2

/-- The set $S(X, \mathcal{P}) \subseteq \mathrm{End}(X)^{\mathrm{op}}$ of underlying
transformations of units of `partitionSubmonoid P`. -/
def partitionUnits (P : I → Set X) : Set (Function.End X)ᵐᵒᵖ :=
  {f | ∃ u : (partitionSubmonoid P)ˣ, ((u : partitionSubmonoid P) : (Function.End X)ᵐᵒᵖ) = f}

/-- Definitional unfolding of `Semigroup.partitionUnits`. -/
lemma partitionUnits_def (P : I → Set X) :
    partitionUnits P =
      {f | ∃ u : (partitionSubmonoid P)ˣ,
        ((u : partitionSubmonoid P) : (Function.End X)ᵐᵒᵖ) = f} := by
  rfl

/-- Coercion membership characterization for `Semigroup.partitionUnits`. -/
@[simp, grind =]
theorem coe_mem_partitionUnits_iff {P : I → Set X} {f : partitionSubmonoid P} :
    (f : (Function.End X)ᵐᵒᵖ) ∈ partitionUnits P ↔ IsUnit f :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, congrArg Subtype.val hu⟩⟩

/-- An element `f : partitionSubmonoid P` is a unit of $T(X, \mathcal{P})$ iff every block
restriction `blockRestriction hP f i` is bijective and `partitionCharacter hP f` is a unit of
`(Function.End I)ᵐᵒᵖ` (Sarkar–Singh 2021, Theorem 5.8). -/
theorem isUnit_partitionSubmonoid_iff (hP : IndexedPartition P) (f : partitionSubmonoid P) :
    IsUnit f ↔
      (∀ i : I, Function.Bijective (blockRestriction hP f i)) ∧
        IsUnit (partitionCharacter hP f) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun i ↦ ⟨?_, ?_⟩, IsUnit.map (partitionCharacter hP) u.isUnit⟩
    · intro x₁ x₂ hx
      have hfx : u.val.1.unop x₁.1 = u.val.1.unop x₂.1 := congrArg Subtype.val hx
      have hinv : ∀ x : X, u.inv.1.unop (u.val.1.unop x) = x := fun x ↦
        congrFun (congrArg MulOpposite.unop (congrArg Subtype.val u.val_inv)) x
      exact Subtype.ext (by rw [← hinv x₁.1, hfx, hinv x₂.1])
    · intro y
      have hji :
          (partitionCharacter hP u.inv).unop ((partitionCharacter hP u.val).unop i) = i := by
        change (partitionCharacter hP u.val * partitionCharacter hP u.inv).unop i = i
        rw [← map_mul, u.val_inv, map_one]
        rfl
      have hy_mem' :
          u.inv.1.unop y.1 ∈
            P ((partitionCharacter hP u.inv).unop ((partitionCharacter hP u.val).unop i)) :=
        image_block_subset_partitionCharacter hP u.inv
          ((partitionCharacter hP u.val).unop i) ⟨y.1, y.2, rfl⟩
      have hy_mem : u.inv.1.unop y.1 ∈ P i := by rwa [hji] at hy_mem'
      refine ⟨⟨u.inv.1.unop y.1, hy_mem⟩, Subtype.ext ?_⟩
      exact congrFun (congrArg MulOpposite.unop (congrArg Subtype.val u.inv_val)) y.1
  · rintro ⟨hbij, hχ⟩
    let σ : Equiv.Perm I := permOfUnitEndOp hχ.unit
    have hσ : ∀ i : I, σ i = (partitionCharacter hP f).unop i := fun i ↦
      congrFun (congrArg MulOpposite.unop hχ.unit_spec) i
    have hinj : Function.Injective f.1.unop := by
      intro x₁ x₂ hfx
      have hidx : hP.index x₁ = hP.index x₂ := by
        apply σ.injective
        rw [hσ, hσ, ← index_unop_apply_eq_partitionCharacter,
          ← index_unop_apply_eq_partitionCharacter, hfx]
      let i : I := hP.index x₁
      have hx₁ : x₁ ∈ P i := hP.mem_index x₁
      have hx₂ : x₂ ∈ P i := hP.mem_iff_index_eq.mpr hidx.symm
      exact congrArg Subtype.val ((hbij i).1 (Subtype.ext hfx :
        blockRestriction hP f i ⟨x₁, hx₁⟩ = blockRestriction hP f i ⟨x₂, hx₂⟩))
    have hsurj : Function.Surjective f.1.unop := by
      intro y
      let j : I := hP.index y
      let i : I := σ.symm j
      have hy' : y ∈ P ((partitionCharacter hP f).unop i) := by
        rw [← hσ i, σ.apply_symm_apply]
        exact hP.mem_index y
      obtain ⟨x, hx⟩ := (hbij i).2 ⟨y, hy'⟩
      exact ⟨x.1, congrArg Subtype.val hx⟩
    let φ : Equiv.Perm X := Equiv.ofBijective f.1.unop ⟨hinj, hsurj⟩
    let gOp : (Function.End X)ᵐᵒᵖ := MulOpposite.op (⇑φ.symm : Function.End X)
    have hg_mem : gOp ∈ partitionSubmonoid P := by
      rw [mem_partitionSubmonoid_iff, preservesPartition_iff]
      intro j
      let i : I := σ.symm j
      refine ⟨i, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hy' : y ∈ P ((partitionCharacter hP f).unop i) := by rwa [← hσ i, σ.apply_symm_apply]
      obtain ⟨x, hx⟩ := (hbij i).2 ⟨y, hy'⟩
      have hφx : φ x.1 = y := congrArg Subtype.val hx
      change φ.symm y ∈ P i
      rw [← hφx, φ.symm_apply_apply]
      exact x.2
    exact ⟨⟨f, ⟨gOp, hg_mem⟩,
      Subtype.ext (MulOpposite.unop_injective (funext φ.symm_apply_apply)),
      Subtype.ext (MulOpposite.unop_injective (funext φ.apply_symm_apply))⟩, rfl⟩

/-- Bijective-character form of `Semigroup.isUnit_partitionSubmonoid_iff`. -/
theorem isUnit_partitionSubmonoid_iff_bijective (hP : IndexedPartition P)
    (f : partitionSubmonoid P) :
    IsUnit f ↔
      (∀ i : I, Function.Bijective (blockRestriction hP f i)) ∧
        Function.Bijective (partitionCharacter hP f).unop := by
  rw [isUnit_partitionSubmonoid_iff, isUnit_endOp_iff_bijective_unop]

end BlockFamilyAndUnits

/-! ### 5. Submonoids $\mathcal{B}(X, \mathcal{P})$, $\Sigma(X, \mathcal{P})$, and
$T_{E^*}(X)$ -/

section Submonoids

variable {I : Type v} {X : Type u} {P : I → Set X}

/-- Purisang–Rakbud's submonoid $\mathcal{B}(X, \mathcal{P}) \le \mathrm{End}(X)^{\mathrm{op}}$ of
partition-preserving transformations whose character is a unit (bijection on `I`). -/
def bijectiveCharacterSubmonoid (hP : IndexedPartition P) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {f | ∃ hf : f ∈ partitionSubmonoid P, IsUnit (partitionCharacter hP ⟨f, hf⟩)}
  one_mem' := ⟨(partitionSubmonoid P).one_mem, by
    change IsUnit (partitionCharacter hP 1)
    rw [map_one]
    exact isUnit_one⟩
  mul_mem' {f g} := by
    rintro ⟨hf, huf⟩ ⟨hg, hug⟩
    refine ⟨(partitionSubmonoid P).mul_mem hf hg, ?_⟩
    change IsUnit (partitionCharacter hP (⟨f, hf⟩ * ⟨g, hg⟩))
    rw [map_mul]
    exact huf.mul hug

/-- Definitional unfolding of `Semigroup.bijectiveCharacterSubmonoid`. -/
lemma bijectiveCharacterSubmonoid_def (hP : IndexedPartition P) :
    (bijectiveCharacterSubmonoid hP : Set (Function.End X)ᵐᵒᵖ) =
      {f | ∃ hf : f ∈ partitionSubmonoid P, IsUnit (partitionCharacter hP ⟨f, hf⟩)} := by
  rfl

/-- Membership characterization for `Semigroup.bijectiveCharacterSubmonoid`. -/
@[simp, grind =]
theorem mem_bijectiveCharacterSubmonoid_iff (hP : IndexedPartition P) {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ bijectiveCharacterSubmonoid hP ↔
      ∃ hf : f ∈ partitionSubmonoid P, IsUnit (partitionCharacter hP ⟨f, hf⟩) := by
  rfl

/-- Inclusion `bijectiveCharacterSubmonoid hP ≤ partitionSubmonoid P`. -/
theorem bijectiveCharacterSubmonoid_le_partitionSubmonoid (hP : IndexedPartition P) :
    bijectiveCharacterSubmonoid hP ≤ partitionSubmonoid P :=
  fun _ ⟨hf, _⟩ ↦ hf

/-- Canonical monoid inclusion $\mathcal{B}(X, \mathcal{P}) \hookrightarrow T(X, \mathcal{P})$. -/
def toPartitionSubmonoid (hP : IndexedPartition P) :
    bijectiveCharacterSubmonoid hP →* partitionSubmonoid P :=
  Submonoid.inclusion (bijectiveCharacterSubmonoid_le_partitionSubmonoid hP)

/-- Definitional unfolding of `Semigroup.toPartitionSubmonoid`. -/
lemma toPartitionSubmonoid_def (hP : IndexedPartition P) :
    toPartitionSubmonoid hP =
      Submonoid.inclusion (bijectiveCharacterSubmonoid_le_partitionSubmonoid hP) := by
  rfl

/-- Coercion evaluation of `Semigroup.toPartitionSubmonoid`. -/
@[simp, grind =]
theorem coe_toPartitionSubmonoid (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) :
    ((toPartitionSubmonoid hP f : partitionSubmonoid P) : (Function.End X)ᵐᵒᵖ) = f := by
  rfl

/-- The index permutation $\chi^{(f)} \in \mathrm{Sym}(I)$ induced by an element
`f : bijectiveCharacterSubmonoid hP`. -/
noncomputable def charPerm (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) :
    Equiv.Perm I :=
  permOfUnitEndOp f.2.choose_spec.unit

/-- Pointwise characterization of `Semigroup.charPerm` as a permutation of `I`. -/
lemma charPerm_def (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) :
    ⇑(charPerm hP f) = (partitionCharacter hP (toPartitionSubmonoid hP f)).unop := by
  funext i
  change f.2.choose_spec.unit.val.unop i = _
  rw [f.2.choose_spec.unit_spec]
  rfl

/-- Pointwise evaluation of `Semigroup.charPerm`. -/
@[simp, grind =]
theorem charPerm_apply (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) (i : I) :
    charPerm hP f i = (partitionCharacter hP (toPartitionSubmonoid hP f)).unop i :=
  congrFun (charPerm_def hP f) i

/-- The identity of `bijectiveCharacterSubmonoid hP` has trivial character permutation. -/
@[simp]
theorem charPerm_one (hP : IndexedPartition P) : charPerm hP 1 = 1 := by
  ext i
  rw [charPerm_apply, map_one, map_one]
  rfl

/-- Diagram-order multiplicativity of `Semigroup.charPerm`:
`charPerm hP (f * g) = (charPerm hP f).trans (charPerm hP g)`. -/
@[simp]
theorem charPerm_mul (hP : IndexedPartition P) (f g : bijectiveCharacterSubmonoid hP) :
    charPerm hP (f * g) = (charPerm hP f).trans (charPerm hP g) := by
  ext i
  simp only [charPerm_apply, map_mul, Equiv.trans_apply]
  rfl

/-- Every `f : bijectiveCharacterSubmonoid hP` maps `P i` into `P (charPerm hP f i)`. -/
theorem image_block_subset_charPerm (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP)
    (i : I) :
    f.1.unop '' P i ⊆ P (charPerm hP f i) :=
  charPerm_apply hP f i ▸ image_block_subset_partitionCharacter hP (toPartitionSubmonoid hP f) i

/-- Characterization of `charPerm hP f i = j` by `f.1.unop '' P i ⊆ P j`. -/
theorem charPerm_apply_eq_iff (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP)
    {i j : I} :
    charPerm hP f i = j ↔ f.1.unop '' P i ⊆ P j := by
  rw [charPerm_apply]
  exact partitionCharacter_unop_apply_eq_iff hP (toPartitionSubmonoid hP f)

/-- Index-commutation identity `hP.index (f.1.unop x) = charPerm hP f (hP.index x)` for
`f : bijectiveCharacterSubmonoid hP`. -/
theorem index_unop_apply_eq_charPerm (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) (x : X) :
    hP.index (f.1.unop x) = charPerm hP f (hP.index x) := by
  rw [charPerm_apply]
  exact index_unop_apply_eq_partitionCharacter hP (toPartitionSubmonoid hP f) x

/-- Block restriction $f|_{P_i} : P_i \to P_{\chi^{(f)}(i)}$ of an element
`f : bijectiveCharacterSubmonoid hP`. -/
noncomputable def bijectiveBlockRestriction (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) (i : I) :
    ↥(P i) → ↥(P (charPerm hP f i)) :=
  fun x ↦ ⟨f.1.unop x.1, image_block_subset_charPerm hP f i ⟨x.1, x.2, rfl⟩⟩

/-- Definitional unfolding of `Semigroup.bijectiveBlockRestriction`. -/
lemma bijectiveBlockRestriction_def (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP)
    (i : I) :
    bijectiveBlockRestriction hP f i =
      fun x ↦ ⟨f.1.unop x.1, image_block_subset_charPerm hP f i ⟨x.1, x.2, rfl⟩⟩ := by
  rfl

/-- Coercion evaluation of `Semigroup.bijectiveBlockRestriction`. -/
@[simp, grind =]
theorem coe_bijectiveBlockRestriction_apply (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) (i : I) (x : ↥(P i)) :
    (bijectiveBlockRestriction hP f i x : X) = f.1.unop x.1 := by
  rfl

/-- Construct an element of `bijectiveCharacterSubmonoid hP` from a self-map `f₀ : X → X` and an
index permutation `α : Equiv.Perm I` mapping every block `P i` into `P (α i)`. -/
def mkBijectiveCharacter (hP : IndexedPartition P) (f₀ : X → X) (α : Equiv.Perm I)
    (hf₀ : ∀ i : I, f₀ '' P i ⊆ P (α i)) : bijectiveCharacterSubmonoid hP :=
  ⟨MulOpposite.op f₀, by
    have hmem : MulOpposite.op (f₀ : Function.End X) ∈ partitionSubmonoid P :=
      mem_partitionSubmonoid_iff.mpr (preservesPartition_iff.mpr fun i ↦ ⟨α i, hf₀ i⟩)
    have hchar : partitionCharacter hP ⟨MulOpposite.op f₀, hmem⟩ =
        MulOpposite.op (⇑α : Function.End I) :=
      MulOpposite.unop_injective (funext fun i ↦
        (partitionCharacter_unop_apply_eq_iff hP ⟨MulOpposite.op f₀, hmem⟩).mpr (hf₀ i))
    refine ⟨hmem, ?_⟩
    rw [hchar]
    exact (unitEndOpOfPerm α).isUnit⟩

/-- Definitional unfolding of `Semigroup.mkBijectiveCharacter` on the underlying opposite map. -/
lemma mkBijectiveCharacter_def (hP : IndexedPartition P) (f₀ : X → X) (α : Equiv.Perm I)
    (hf₀ : ∀ i : I, f₀ '' P i ⊆ P (α i)) :
    ((mkBijectiveCharacter hP f₀ α hf₀ : bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ) =
      MulOpposite.op f₀ := by
  rfl

/-- Pointwise evaluation of `Semigroup.mkBijectiveCharacter`. -/
@[simp, grind =]
theorem unop_coe_mkBijectiveCharacter_apply (hP : IndexedPartition P) (f₀ : X → X)
    (α : Equiv.Perm I) (hf₀ : ∀ i : I, f₀ '' P i ⊆ P (α i)) (x : X) :
    ((mkBijectiveCharacter hP f₀ α hf₀ : bijectiveCharacterSubmonoid hP) :
      (Function.End X)ᵐᵒᵖ).unop x = f₀ x := by
  rfl

/-- Character permutation of `Semigroup.mkBijectiveCharacter`. -/
@[simp, grind =]
theorem charPerm_mkBijectiveCharacter (hP : IndexedPartition P) (f₀ : X → X) (α : Equiv.Perm I)
    (hf₀ : ∀ i : I, f₀ '' P i ⊆ P (α i)) :
    charPerm hP (mkBijectiveCharacter hP f₀ α hf₀) = α := by
  ext i
  exact (charPerm_apply_eq_iff hP (mkBijectiveCharacter hP f₀ α hf₀)).mpr (hf₀ i)

/-- For `f ∈ partitionSubmonoid P`, `Set.range f.unop` meets every block `P i` iff
`(partitionCharacter hP ⟨f, hf⟩).unop` is surjective. -/
theorem forall_range_inter_nonempty_iff_surjective_partitionCharacter (hP : IndexedPartition P)
    {f : (Function.End X)ᵐᵒᵖ} (hf : f ∈ partitionSubmonoid P) :
    (∀ i : I, (Set.range f.unop ∩ P i).Nonempty) ↔
      Function.Surjective (partitionCharacter hP ⟨f, hf⟩).unop := by
  constructor
  · intro h i
    obtain ⟨_, ⟨x, rfl⟩, hxi⟩ := h i
    refine ⟨hP.index x, ?_⟩
    rw [← index_unop_apply_eq_partitionCharacter hP ⟨f, hf⟩ x]
    exact hP.mem_iff_index_eq.mp hxi
  · intro hsurj i
    obtain ⟨k, rfl⟩ := hsurj i
    exact ⟨f.unop (hP.some k), ⟨hP.some k, rfl⟩,
      image_block_subset_partitionCharacter hP ⟨f, hf⟩ k ⟨hP.some k, hP.some_mem k, rfl⟩⟩

/-- The *range-intersecting submonoid*
$\Sigma(X, \mathcal{P}) = \{f \in T(X, \mathcal{P}) \mid \forall i \in I,\,
\mathrm{im}(f) \cap P_i \neq \emptyset\}$ of transformations with surjective character. -/
def rangeIntersectingSubmonoid (hP : IndexedPartition P) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {f | f ∈ partitionSubmonoid P ∧ ∀ i : I, (Set.range f.unop ∩ P i).Nonempty}
  one_mem' := ⟨(partitionSubmonoid P).one_mem,
    fun i ↦ ⟨hP.some i, ⟨hP.some i, rfl⟩, hP.some_mem i⟩⟩
  mul_mem' {f g} := by
    rintro ⟨hf, hrf⟩ ⟨hg, hrg⟩
    refine ⟨(partitionSubmonoid P).mul_mem hf hg, ?_⟩
    rw [forall_range_inter_nonempty_iff_surjective_partitionCharacter hP
      ((partitionSubmonoid P).mul_mem hf hg)]
    have hsf := (forall_range_inter_nonempty_iff_surjective_partitionCharacter hP hf).mp hrf
    have hsg := (forall_range_inter_nonempty_iff_surjective_partitionCharacter hP hg).mp hrg
    have hmul : partitionCharacter hP ⟨f * g, (partitionSubmonoid P).mul_mem hf hg⟩ =
        partitionCharacter hP ⟨f, hf⟩ * partitionCharacter hP ⟨g, hg⟩ :=
      map_mul (partitionCharacter hP) ⟨f, hf⟩ ⟨g, hg⟩
    rw [hmul]
    exact hsg.comp hsf

/-- Definitional unfolding of `Semigroup.rangeIntersectingSubmonoid`. -/
lemma rangeIntersectingSubmonoid_def (hP : IndexedPartition P) :
    (rangeIntersectingSubmonoid hP : Set (Function.End X)ᵐᵒᵖ) =
      {f | f ∈ partitionSubmonoid P ∧ ∀ i : I, (Set.range f.unop ∩ P i).Nonempty} := by
  rfl

/-- Membership characterization for `Semigroup.rangeIntersectingSubmonoid`. -/
@[simp, grind =]
theorem mem_rangeIntersectingSubmonoid_iff (hP : IndexedPartition P) {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ rangeIntersectingSubmonoid hP ↔
      f ∈ partitionSubmonoid P ∧ ∀ i : I, (Set.range f.unop ∩ P i).Nonempty := by
  rfl

/-- Surjective-character characterization of `Semigroup.rangeIntersectingSubmonoid`. -/
theorem mem_rangeIntersectingSubmonoid_iff_surjective_partitionCharacter (hP : IndexedPartition P)
    {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ rangeIntersectingSubmonoid hP ↔
      ∃ hf : f ∈ partitionSubmonoid P, Function.Surjective (partitionCharacter hP ⟨f, hf⟩).unop :=
  ⟨fun ⟨hf, hr⟩ ↦
      ⟨hf, (forall_range_inter_nonempty_iff_surjective_partitionCharacter hP hf).mp hr⟩,
    fun ⟨hf, hs⟩ ↦
      ⟨hf, (forall_range_inter_nonempty_iff_surjective_partitionCharacter hP hf).mpr hs⟩⟩

/-- For `f ∈ partitionSubmonoid P`, `f` both preserves and reflects `hP.setoid` iff
`(partitionCharacter hP ⟨f, hf⟩).unop` is injective. -/
theorem forall_setoid_iff_injective_partitionCharacter (hP : IndexedPartition P)
    {f : (Function.End X)ᵐᵒᵖ} (hf : f ∈ partitionSubmonoid P) :
    (∀ x y : X, hP.setoid x y ↔ hP.setoid (f.unop x) (f.unop y)) ↔
      Function.Injective (partitionCharacter hP ⟨f, hf⟩).unop := by
  constructor
  · intro h i₁ i₂ hχ
    have hsome : hP.index (hP.some i₁) = hP.index (hP.some i₂) :=
      (h (hP.some i₁) (hP.some i₂)).mpr hχ
    rwa [hP.index_some, hP.index_some] at hsome
  · intro hinj x y
    change hP.index x = hP.index y ↔
      hP.index ((⟨f, hf⟩ : partitionSubmonoid P).1.unop x) =
        hP.index ((⟨f, hf⟩ : partitionSubmonoid P).1.unop y)
    rw [index_unop_apply_eq_partitionCharacter, index_unop_apply_eq_partitionCharacter]
    exact hinj.eq_iff.symm

/-- The *double-direction submonoid*
$T_{E^*}(X) = \{f \in \mathrm{End}(X)^{\mathrm{op}} \mid \forall x, y \in X,\,
(x, y) \in E \iff (f(x), f(y)) \in E\}$ of transformations preserving and reflecting `hP.setoid`. -/
def doubleDirectionSubmonoid (hP : IndexedPartition P) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {f | ∀ x y : X, hP.setoid x y ↔ hP.setoid (f.unop x) (f.unop y)}
  one_mem' _ _ := Iff.rfl
  mul_mem' hf hg x y := (hf x y).trans (hg _ _)

/-- Definitional unfolding of `Semigroup.doubleDirectionSubmonoid`. -/
lemma doubleDirectionSubmonoid_def (hP : IndexedPartition P) :
    (doubleDirectionSubmonoid hP : Set (Function.End X)ᵐᵒᵖ) =
      {f | ∀ x y : X, hP.setoid x y ↔ hP.setoid (f.unop x) (f.unop y)} := by
  rfl

/-- Membership characterization for `Semigroup.doubleDirectionSubmonoid`. -/
@[simp, grind =]
theorem mem_doubleDirectionSubmonoid_iff (hP : IndexedPartition P) {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ doubleDirectionSubmonoid hP ↔
      ∀ x y : X, hP.setoid x y ↔ hP.setoid (f.unop x) (f.unop y) := by
  rfl

/-- Injective-character characterization of `Semigroup.doubleDirectionSubmonoid`. -/
theorem mem_doubleDirectionSubmonoid_iff_injective_partitionCharacter (hP : IndexedPartition P)
    {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ doubleDirectionSubmonoid hP ↔
      ∃ hf : f ∈ partitionSubmonoid P, Function.Injective (partitionCharacter hP ⟨f, hf⟩).unop :=
  ⟨fun h ↦
      let hf := (mem_partitionSubmonoid_iff_setoid hP).mpr fun x y hxy ↦ (h x y).mp hxy
      ⟨hf, (forall_setoid_iff_injective_partitionCharacter hP hf).mp h⟩,
    fun ⟨hf, hinj⟩ ↦ (forall_setoid_iff_injective_partitionCharacter hP hf).mpr hinj⟩

/-- Bridge identifying `Semigroup.doubleDirectionSubmonoid hP` with
`Semigroup.doubleEquivPreserving hP.setoid`. -/
theorem mem_doubleDirectionSubmonoid_iff_mem_doubleEquivPreserving (hP : IndexedPartition P)
    {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ doubleDirectionSubmonoid hP ↔
      ∃ hf : f ∈ equivPreserving hP.setoid, ⟨f, hf⟩ ∈ doubleEquivPreserving hP.setoid := by
  rw [mem_doubleDirectionSubmonoid_iff]
  exact ⟨fun h ↦ ⟨fun _ _ hxy ↦ (h _ _).mp hxy, fun _ _ ↦ h _ _⟩,
    fun ⟨_, hd⟩ x y ↦ @hd x y⟩

/-- Bridge identifying `Semigroup.bijectiveCharacterSubmonoid hP` with
`Semigroup.regDoubleEquivPreserving hP.setoid`. -/
theorem mem_bijectiveCharacterSubmonoid_iff_mem_regDoubleEquivPreserving (hP : IndexedPartition P)
    {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ bijectiveCharacterSubmonoid hP ↔
      ∃ hf : f ∈ equivPreserving hP.setoid, ⟨f, hf⟩ ∈ regDoubleEquivPreserving hP.setoid := by
  have heq : ∀ {hf₁ : f ∈ partitionSubmonoid P} {hf₂ : f ∈ equivPreserving hP.setoid},
      Function.Bijective (partitionCharacter hP ⟨f, hf₁⟩).unop ↔
        Function.Bijective (equivPreservingQuotMap (E := hP.setoid) ⟨f, hf₂⟩) := by
    intro hf₁ hf₂
    let e := hP.equivQuotient
    let χ : I → I := (partitionCharacter hP ⟨f, hf₁⟩).unop
    let qmap : hP.Quotient → hP.Quotient := equivPreservingQuotMap (E := hP.setoid) ⟨f, hf₂⟩
    have hconj : qmap = ⇑e ∘ χ ∘ ⇑e.symm := by
      funext q
      refine Quotient.inductionOn q fun x ↦ ?_
      change equivPreservingQuotMap (E := hP.setoid) ⟨f, hf₂⟩ (Quotient.mk hP.setoid x) =
        e (χ (e.symm (hP.proj x)))
      rw [equivPreservingQuotMap_mk, IndexedPartition.equivQuotient_symm_proj_apply]
      have hidx := index_unop_apply_eq_partitionCharacter hP ⟨f, hf₁⟩ x
      dsimp only [χ]
      rw [← hidx]
      exact (hP.equivQuotient_index_apply (f.unop x)).symm
    change Function.Bijective χ ↔ Function.Bijective qmap
    rw [hconj]
    refine ⟨fun hχ ↦ e.bijective.comp (hχ.comp e.symm.bijective), fun hq ↦ ?_⟩
    have h' : Function.Bijective (⇑e.symm ∘ (⇑e ∘ χ ∘ ⇑e.symm) ∘ ⇑e) :=
      e.symm.bijective.comp (hq.comp e.bijective)
    have hid : (⇑e.symm ∘ (⇑e ∘ χ ∘ ⇑e.symm) ∘ ⇑e) = χ :=
      funext fun i ↦ by
        dsimp only [Function.comp_apply]
        rw [e.symm_apply_apply, e.symm_apply_apply]
    rwa [hid] at h'
  constructor
  · rintro ⟨hf, hunit⟩
    have hfE : f ∈ equivPreserving hP.setoid := partitionSubmonoid_eq_equivPreserving hP ▸ hf
    have hbij : Function.Bijective (partitionCharacter hP ⟨f, hf⟩).unop :=
      isUnit_endOp_iff_bijective_unop.mp hunit
    have hqbij : Function.Bijective (equivPreservingQuotMap (E := hP.setoid) ⟨f, hfE⟩) :=
      heq.mp hbij
    exact ⟨hfE, mem_regDoubleEquivPreserving_iff_bijective_quotMap.mpr
      ⟨mem_doubleEquivPreserving_iff_quotMap_injective.mpr hqbij.1, hqbij⟩⟩
  · rintro ⟨hfE, hreg⟩
    have hf : f ∈ partitionSubmonoid P := (partitionSubmonoid_eq_equivPreserving hP).symm ▸ hfE
    obtain ⟨-, hqbij⟩ := mem_regDoubleEquivPreserving_iff_bijective_quotMap.mp hreg
    exact ⟨hf, isUnit_endOp_iff_bijective_unop.mpr (heq.mpr hqbij)⟩

/-- Inclusion `bijectiveCharacterSubmonoid hP ≤ rangeIntersectingSubmonoid hP`. -/
theorem bijectiveCharacterSubmonoid_le_rangeIntersectingSubmonoid (hP : IndexedPartition P) :
    bijectiveCharacterSubmonoid hP ≤ rangeIntersectingSubmonoid hP := by
  intro f ⟨hf, hunit⟩
  rw [mem_rangeIntersectingSubmonoid_iff_surjective_partitionCharacter]
  exact ⟨hf, (isUnit_endOp_iff_bijective_unop.mp hunit).2⟩

/-- Inclusion `bijectiveCharacterSubmonoid hP ≤ doubleDirectionSubmonoid hP`. -/
theorem bijectiveCharacterSubmonoid_le_doubleDirectionSubmonoid (hP : IndexedPartition P) :
    bijectiveCharacterSubmonoid hP ≤ doubleDirectionSubmonoid hP := by
  intro f ⟨hf, hunit⟩
  rw [mem_doubleDirectionSubmonoid_iff_injective_partitionCharacter]
  exact ⟨hf, (isUnit_endOp_iff_bijective_unop.mp hunit).1⟩

/-- Exact intersection identity $\mathcal{B}(X, \mathcal{P}) = \Sigma(X, \mathcal{P}) \cap
T_{E^*}(X)$. -/
theorem bijectiveCharacterSubmonoid_eq_rangeIntersecting_inf_doubleDirection
    (hP : IndexedPartition P) :
    bijectiveCharacterSubmonoid hP =
      rangeIntersectingSubmonoid hP ⊓ doubleDirectionSubmonoid hP := by
  refine le_antisymm
    (le_inf (bijectiveCharacterSubmonoid_le_rangeIntersectingSubmonoid hP)
      (bijectiveCharacterSubmonoid_le_doubleDirectionSubmonoid hP)) ?_
  intro f ⟨hr, hd⟩
  obtain ⟨hf, hsurj⟩ := (mem_rangeIntersectingSubmonoid_iff_surjective_partitionCharacter hP).mp hr
  obtain ⟨_, hinj⟩ := (mem_doubleDirectionSubmonoid_iff_injective_partitionCharacter hP).mp hd
  exact ⟨hf, isUnit_endOp_iff_bijective_unop.mpr ⟨hinj, hsurj⟩⟩

/-- On a single-block partition (`[Subsingleton I]`),
$\mathcal{B}(X, \mathcal{P}) = \mathrm{End}(X)^{\mathrm{op}}$. -/
theorem bijectiveCharacterSubmonoid_eq_top_of_subsingleton [Subsingleton I]
    (hP : IndexedPartition P) :
    bijectiveCharacterSubmonoid hP = ⊤ := by
  ext f
  simp only [mem_bijectiveCharacterSubmonoid_iff, Submonoid.mem_top, iff_true]
  have hf : f ∈ partitionSubmonoid P := by
    rw [mem_partitionSubmonoid_iff, preservesPartition_iff]
    intro i
    refine ⟨i, ?_⟩
    rintro y ⟨_, _, rfl⟩
    simpa only [Subsingleton.elim (hP.index (f.unop _)) i] using hP.mem_index (f.unop _)
  exact ⟨hf, isUnit_endOp_iff_bijective_unop.mpr
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun j ↦ ⟨j, Subsingleton.elim _ _⟩⟩⟩

/-- On a discrete singleton partition (`∀ i, (P i).Subsingleton`), membership in
`bijectiveCharacterSubmonoid hP` is equivalent to bijectivity on `X`:
$\mathcal{B}(X, \mathcal{P}) = \mathrm{Sym}(X)$. -/
theorem mem_bijectiveCharacterSubmonoid_iff_bijective_of_subsingleton_blocks
    (hP : IndexedPartition P) (hsing : ∀ i : I, (P i).Subsingleton) {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ bijectiveCharacterSubmonoid hP ↔ Function.Bijective f.unop := by
  have hsome_idx : ∀ x : X, hP.some (hP.index x) = x := fun x ↦
    hsing (hP.index x) (hP.some_mem (hP.index x)) (hP.mem_index x)
  let e : X ≃ I :=
    { toFun := hP.index, invFun := hP.some, left_inv := hsome_idx, right_inv := hP.index_some }
  have hf_mem : f ∈ partitionSubmonoid P := by
    rw [mem_partitionSubmonoid_iff_setoid hP]
    intro x y hxy
    have hxy_eq : x = y := by rw [← hsome_idx x, ← hsome_idx y]; exact congrArg hP.some hxy
    rw [hxy_eq]
  rw [mem_bijectiveCharacterSubmonoid_iff]
  simp only [hf_mem, exists_true_left, isUnit_endOp_iff_bijective_unop]
  let g : X → X := f.unop
  have hcomp : (partitionCharacter hP ⟨f, hf_mem⟩).unop = ⇑e ∘ g ∘ ⇑e.symm := rfl
  change Function.Bijective (partitionCharacter hP ⟨f, hf_mem⟩).unop ↔ Function.Bijective g
  rw [hcomp]
  refine ⟨fun h ↦ ?_, fun hf ↦ e.bijective.comp (hf.comp e.symm.bijective)⟩
  have h' : Function.Bijective (⇑e.symm ∘ (⇑e ∘ g ∘ ⇑e.symm) ∘ ⇑e) :=
    e.symm.bijective.comp (h.comp e.bijective)
  have hid : (⇑e.symm ∘ (⇑e ∘ g ∘ ⇑e.symm) ∘ ⇑e) = g :=
    funext fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [e.symm_apply_apply, e.symm_apply_apply]
  rwa [hid] at h'

/-- When the index type `I` is finite, $\mathcal{B}(X, \mathcal{P}) = \Sigma(X, \mathcal{P})$
(Sarkar–Singh 2021, Corollary 3.5). -/
theorem bijectiveCharacterSubmonoid_eq_rangeIntersectingSubmonoid_of_finite [Finite I]
    (hP : IndexedPartition P) :
    bijectiveCharacterSubmonoid hP = rangeIntersectingSubmonoid hP := by
  ext f
  rw [mem_bijectiveCharacterSubmonoid_iff,
    mem_rangeIntersectingSubmonoid_iff_surjective_partitionCharacter]
  exact exists_congr fun _ ↦
    isUnit_endOp_iff_bijective_unop.trans Finite.surjective_iff_bijective.symm

/-- When the index type `I` is finite, $\mathcal{B}(X, \mathcal{P}) = T_{E^*}(X)$
(Sarkar–Singh 2021, Corollary 3.5). -/
theorem bijectiveCharacterSubmonoid_eq_doubleDirectionSubmonoid_of_finite [Finite I]
    (hP : IndexedPartition P) :
    bijectiveCharacterSubmonoid hP = doubleDirectionSubmonoid hP := by
  ext f
  rw [mem_bijectiveCharacterSubmonoid_iff,
    mem_doubleDirectionSubmonoid_iff_injective_partitionCharacter]
  exact exists_congr fun _ ↦
    isUnit_endOp_iff_bijective_unop.trans Finite.injective_iff_bijective.symm

end Submonoids

/-! ### 6. Infinite-Partition Separation Witness on $\mathbb{N}$ -/

section SeparationWitness

/-- Canonical singleton `IndexedPartition` of `ℕ` (`P n = {n}`). -/
def natSingletonPartition : IndexedPartition (fun n : ℕ ↦ ({n} : Set ℕ)) where
  eq_of_mem hi hj := hi.symm.trans hj
  some n := n
  some_mem _ := rfl
  index n := n
  mem_index _ := rfl

/-- On the infinite singleton partition `natSingletonPartition` of `ℕ`,
`bijectiveCharacterSubmonoid` is strictly smaller than both `rangeIntersectingSubmonoid` and
`doubleDirectionSubmonoid`. -/
theorem rangeIntersecting_and_doubleDirection_strict_natSingletonPartition :
    bijectiveCharacterSubmonoid natSingletonPartition <
        rangeIntersectingSubmonoid natSingletonPartition ∧
      bijectiveCharacterSubmonoid natSingletonPartition <
        doubleDirectionSubmonoid natSingletonPartition := by
  have hsing : ∀ n : ℕ, ({n} : Set ℕ).Subsingleton := fun _ _ hx _ hy ↦ hx.trans hy.symm
  refine ⟨lt_of_le_of_ne
      (bijectiveCharacterSubmonoid_le_rangeIntersectingSubmonoid natSingletonPartition) fun h ↦ ?_,
    lt_of_le_of_ne
      (bijectiveCharacterSubmonoid_le_doubleDirectionSubmonoid natSingletonPartition) fun h ↦ ?_⟩
  · let predOp : (Function.End ℕ)ᵐᵒᵖ := MulOpposite.op (Nat.pred : Function.End ℕ)
    have hmem : predOp ∈ rangeIntersectingSubmonoid natSingletonPartition := by
      refine ⟨fun n ↦ ⟨Nat.pred n, ?_⟩, fun n ↦ ⟨n, ⟨n + 1, rfl⟩, rfl⟩⟩
      rintro _ ⟨x, rfl : x = n, rfl⟩
      rfl
    have hbij : Function.Bijective predOp.unop :=
      (mem_bijectiveCharacterSubmonoid_iff_bijective_of_subsingleton_blocks
        natSingletonPartition hsing).mp (h.symm ▸ hmem)
    exact Nat.zero_ne_one (hbij.1 (rfl : predOp.unop 0 = predOp.unop 1))
  · let succOp : (Function.End ℕ)ᵐᵒᵖ := MulOpposite.op (Nat.succ : Function.End ℕ)
    have hmem : succOp ∈ doubleDirectionSubmonoid natSingletonPartition :=
      fun _ _ ↦ Nat.succ_inj.symm
    have hbij : Function.Bijective succOp.unop :=
      (mem_bijectiveCharacterSubmonoid_iff_bijective_of_subsingleton_blocks
        natSingletonPartition hsing).mp (h.symm ▸ hmem)
    obtain ⟨n, hn⟩ := hbij.2 0
    exact Nat.succ_ne_zero n hn

end SeparationWitness

end Semigroup
