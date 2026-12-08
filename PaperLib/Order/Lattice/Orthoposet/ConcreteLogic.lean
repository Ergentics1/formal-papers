module

public import PaperLib.Order.Lattice.Orthoposet.Basic
public import Mathlib.Order.BooleanSubalgebra

/-!
# Concrete Logics, Concrete Morphisms, Dirac Point States, and the Boolean Set-Algebra Criterion

A concrete logic (or set-representable orthomodular poset) on a point set `P` is a family `L` of
subsets of `P` containing `Set.univ` and closed under set complementation `Aᶜ` and disjoint binary
unions `A ∪ B`. Ordered by inclusion `⊆` with bounds `∅` and `Set.univ` and orthocomplementation
`ᶜ`, every concrete logic forms an orthomodular poset in which orthogonality coincides with set
disjointness, orthogonal joins are disjoint unions, and relative orthogonal differences are `B \ A`.

This module develops concrete logics (`PaperLib.ConcreteLogic`), their closure laws and
intersection order, the induced `OrthomodularPoset` structure and
`PaperLib.Orthoposet.IsSetRepresentable`, concrete morphisms (`PaperLib.ConcreteLogicHom`),
preimage maps (`PaperLib.ConcreteLogicHom.comap`), and concrete isomorphisms
(`PaperLib.ConcreteLogicIso`) along with their equivalences with `PaperLib.OrthoposetHom` and
`PaperLib.OrthoposetIso`, concrete two-valued states and Dirac point states
(`PaperLib.ConcreteLogic.diracState`, `PaperLib.ConcreteLogic.IsDiracState`), lattice-ordered
(`PaperLib.ConcreteLogic.IsLatticeOrdered`), symmetric-difference-closed
(`PaperLib.ConcreteLogic.IsSymmDiffClosed`), and Boolean concrete logics
(`PaperLib.ConcreteLogic.IsBooleanSetAlgebra`), their order isomorphism with
`BooleanSubalgebra (Set P)`, and the equivalence between distributivity of `(L, ⊆)` and closure
under `∪` and `∩`.

## Main definitions

- `PaperLib.ConcreteLogic`, `PaperLib.ConcreteLogic.instOrthoposetCoe`,
  `PaperLib.ConcreteLogic.instOrthomodularPosetCoe`, `PaperLib.ConcreteLogic.disjointUnion`,
  `PaperLib.Orthoposet.IsSetRepresentable`: concrete logics of subsets of `P`, induced
  orthomodular poset structure, and set-representability of abstract orthoposets.
- `PaperLib.ConcreteLogicHom`, `PaperLib.ConcreteLogicHom.equivOrthoposetHom`,
  `PaperLib.ConcreteLogicHom.comap`, `PaperLib.ConcreteLogicIso`,
  `PaperLib.ConcreteLogicIso.equivOrthoposetIso`: bundled concrete morphisms and isomorphisms,
  equivalence with abstract orthoposet morphisms and isomorphisms, and preimage maps.
- `PaperLib.ConcreteLogic.mkTwoValuedState`, `PaperLib.ConcreteLogic.diracState`,
  `PaperLib.ConcreteLogic.IsDiracState`: concrete two-valued states and Dirac point states.
- `PaperLib.ConcreteLogic.IsLatticeOrdered`,
  `PaperLib.ConcreteLogic.toComplOrthomodularLattice`, `PaperLib.ConcreteLogic.IsSymmDiffClosed`,
  `PaperLib.ConcreteLogic.symmDiffElem`, `PaperLib.ConcreteLogic.IsBooleanSetAlgebra`,
  `PaperLib.BooleanSubalgebra.toConcreteLogic`, `PaperLib.ConcreteLogic.toBooleanSubalgebra`,
  `PaperLib.ConcreteLogic.booleanSetAlgebraOrderIso`,
  `PaperLib.ConcreteLogic.IsBooleanSetAlgebra.toBooleanAlgebra`: lattice-ordered,
  symmetric-difference-closed, and Boolean concrete logics, and equivalence with
  `BooleanSubalgebra (Set P)`.

## Main results

- `PaperLib.ConcreteLogic.diff_mem_of_subset`,
  `PaperLib.ConcreteLogic.biUnion_finset_mem_of_pairwise_disjoint`,
  `PaperLib.ConcreteLogic.orthogonal_iff_disjoint`, `PaperLib.ConcreteLogic.coe_orthJoin`,
  `PaperLib.ConcreteLogic.coe_orthDiff`: closure of concrete logics under nested differences and
  finite disjoint unions, and identification of orthogonal joins and relative differences.
- `PaperLib.ConcreteLogic.isSetRepresentable`, `PaperLib.ConcreteLogic.isTwoValuedState_iff`,
  `PaperLib.ConcreteLogic.isDiracState_diracState`,
  `PaperLib.ConcreteLogic.exists_diracState_eq_one_eq_zero_of_not_subset`: set-representability of
  concrete logics, coincidence of concrete and abstract two-valued states, and separation of
  non-nested events by Dirac states.
- `PaperLib.ConcreteLogic.isLatticeOrdered_iff_exists_isLUB`,
  `PaperLib.ConcreteLogic.isBooleanSetAlgebra_iff_union_mem`,
  `PaperLib.ConcreteLogic.isBooleanSetAlgebra_iff_inter_mem`,
  `PaperLib.ConcreteLogic.exists_distribLattice_iff_isBooleanSetAlgebra`,
  `PaperLib.ConcreteLogic.exists_booleanAlgebra_iff_isBooleanSetAlgebra`: De Morgan closure criteria
  and the distributivity criterion for Boolean set-algebras.

## References

- P. Pták, "Concrete Quantum Logics", *International Journal of Theoretical Physics*, 2000,
  `doi:10.1023/a:1003626929648`.
- P. Pták and S. Pulmannová, *Orthomodular Structures as Quantum Logics*,
  Kluwer Academic Publishers, 1991.
- S. Pulmannová and Z. Riečanová, "Representation of Concrete Logics and Concrete Generalized
  Orthomodular Posets", *Reports on Mathematical Physics*, 2014,
  `doi:10.1016/s0034-4877(14)60042-2`.
- D. Burešová and P. Pták, "On the Set-Representable Orthomodular Posets that are
  Point-Distinguishing", *International Journal of Theoretical Physics*, 2023,
  `doi:10.1007/s10773-023-05436-3`.
-/

public section

namespace PaperLib

open Orthoposet OrthomodularPoset

/-- A concrete logic (or set-representable orthomodular poset) on `P`: a family of subsets of `P`
containing `Set.univ` and closed under set complementation `ᶜ` and disjoint binary unions. -/
structure ConcreteLogic (P : Type*) where
  /-- Underlying family of subsets of `P`. -/
  carrier : Set (Set P)
  /-- The ambient set `Set.univ` belongs to the concrete logic. -/
  univ_mem' : Set.univ ∈ carrier
  /-- Closure under set complementation `Aᶜ` in `P`. -/
  compl_mem' : ∀ {A : Set P}, A ∈ carrier → Aᶜ ∈ carrier
  /-- Closure under binary unions of disjoint subsets in the concrete logic. -/
  union_mem_of_disjoint' :
    ∀ {A B : Set P}, A ∈ carrier → B ∈ carrier → Disjoint A B → A ∪ B ∈ carrier

namespace ConcreteLogic

section ClosureAndOrder

variable {P : Type*} {L : ConcreteLogic P}

/-- `SetLike` instance viewing a `ConcreteLogic P` as a family of subsets of `P`. -/
instance instSetLike : SetLike (ConcreteLogic P) (Set P) where
  coe L := L.carrier
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr

/-- Partial order on `ConcreteLogic P` given by inclusion of subset families. -/
instance instPartialOrder : PartialOrder (ConcreteLogic P) := .ofSetLike (ConcreteLogic P)

/-- Normalization of `carrier` membership to `SetLike` membership. -/
@[simp] theorem mem_carrier {A : Set P} : A ∈ L.carrier ↔ A ∈ L := Iff.rfl

/-- Two concrete logics on `P` are equal if they contain the same subsets of `P`. -/
@[ext] theorem ext {L₁ L₂ : ConcreteLogic P} (h : ∀ A : Set P, A ∈ L₁ ↔ A ∈ L₂) : L₁ = L₂ :=
  SetLike.ext h

/-- The ambient set `Set.univ` belongs to every concrete logic. -/
@[simp] theorem univ_mem (L : ConcreteLogic P) : Set.univ ∈ L := L.univ_mem'

/-- Every concrete logic is closed under set complementation `Aᶜ`. -/
theorem compl_mem {A : Set P} (hA : A ∈ L) : Aᶜ ∈ L := L.compl_mem' hA

/-- Set complementation preserves and reflects membership in a concrete logic. -/
@[simp, grind =] theorem compl_mem_iff {A : Set P} : Aᶜ ∈ L ↔ A ∈ L :=
  ⟨fun h ↦ _root_.compl_compl A ▸ L.compl_mem h, L.compl_mem⟩

/-- The empty set `∅` belongs to every concrete logic. -/
@[simp] theorem empty_mem (L : ConcreteLogic P) : (∅ : Set P) ∈ L :=
  Set.compl_univ ▸ L.compl_mem L.univ_mem

/-- Relative complement in `Set.univ` preserves membership in a concrete logic. -/
theorem sdiff_univ_mem {A : Set P} (hA : A ∈ L) : Set.univ \ A ∈ L :=
  Set.compl_eq_univ_sdiff A ▸ L.compl_mem hA

/-- Every concrete logic is closed under binary unions of disjoint subsets. -/
theorem union_mem_of_disjoint {A B : Set P} (hA : A ∈ L) (hB : B ∈ L) (h : Disjoint A B) :
    A ∪ B ∈ L := L.union_mem_of_disjoint' hA hB h

/-- Closure of a concrete logic under binary unions of subsets with empty intersection. -/
theorem union_mem_of_inter_eq_empty {A B : Set P} (hA : A ∈ L) (hB : B ∈ L) (h : A ∩ B = ∅) :
    A ∪ B ∈ L := L.union_mem_of_disjoint hA hB (Set.disjoint_iff_inter_eq_empty.mpr h)

/-- Closure of a concrete logic under binary unions when `A ⊆ Bᶜ`. -/
theorem union_mem_of_subset_compl {A B : Set P} (hA : A ∈ L) (hB : B ∈ L) (h : A ⊆ Bᶜ) :
    A ∪ B ∈ L := L.union_mem_of_disjoint hA hB (Set.disjoint_left.mpr fun _ ha hb ↦ h ha hb)

/-- Every concrete logic is closed under relative differences `B \ A` of nested pairs `A ⊆ B`. -/
theorem diff_mem_of_subset {A B : Set P} (hA : A ∈ L) (hB : B ∈ L) (h : A ⊆ B) : B \ A ∈ L := by
  have hunion : A ∪ Bᶜ ∈ L :=
    L.union_mem_of_disjoint hA (L.compl_mem hB) (Set.disjoint_left.mpr fun _ ha hbc ↦ hbc (h ha))
  have heq : (A ∪ Bᶜ)ᶜ = B \ A := by
    rw [Set.compl_union, _root_.compl_compl, Set.inter_comm, Set.sdiff_eq]
  exact heq ▸ L.compl_mem hunion

open Function in
/-- Every concrete logic is closed under finite unions of pairwise disjoint indexed families. -/
theorem biUnion_finset_mem_of_pairwise_disjoint {ι : Type*} {s : Finset ι} {f : ι → Set P}
    (hd : (s : Set ι).Pairwise (Disjoint on f)) (hf : ∀ i ∈ s, f i ∈ L) : (⋃ i ∈ s, f i) ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert]
    refine L.union_mem_of_disjoint (hf a (Finset.mem_insert_self a t))
      (ih (hd.mono fun _ hx ↦ Finset.mem_insert_of_mem hx)
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hd (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) fun h ↦ hat (h ▸ hi))

/-- Greatest concrete logic `⊤` on `P`, consisting of the full power set `Set.univ`. -/
instance instTop : Top (ConcreteLogic P) where
  top := ⟨Set.univ, Set.mem_univ _, fun _ ↦ Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _⟩

/-- Every subset of `P` belongs to the top concrete logic `⊤`. -/
@[simp] theorem mem_top (A : Set P) : A ∈ (⊤ : ConcreteLogic P) := Set.mem_univ A

/-- Least concrete logic `⊥` on `P`, consisting only of `∅` and `Set.univ`. -/
instance instBot : Bot (ConcreteLogic P) where
  bot := ⟨{∅, Set.univ}, Or.inr rfl, by rintro A (rfl | rfl) <;> simp,
    by rintro A B (rfl | rfl) (rfl | rfl) _ <;> simp⟩

/-- Membership in the least concrete logic `⊥` holds iff the subset is `∅` or `Set.univ`. -/
@[simp, grind =] theorem mem_bot {A : Set P} :
    A ∈ (⊥ : ConcreteLogic P) ↔ A = ∅ ∨ A = Set.univ := Iff.rfl

/-- Binary intersection of concrete logics on `P`. -/
instance instMin : Min (ConcreteLogic P) where
  min L₁ L₂ := ⟨(L₁ : Set (Set P)) ∩ L₂, ⟨L₁.univ_mem, L₂.univ_mem⟩,
    fun h ↦ ⟨L₁.compl_mem h.1, L₂.compl_mem h.2⟩,
    fun hA hB h ↦ ⟨L₁.union_mem_of_disjoint hA.1 hB.1 h, L₂.union_mem_of_disjoint hA.2 hB.2 h⟩⟩

/-- Membership in the binary intersection `L₁ ⊓ L₂` of concrete logics. -/
@[simp, grind =] theorem mem_inf {L₁ L₂ : ConcreteLogic P} {A : Set P} :
    A ∈ L₁ ⊓ L₂ ↔ A ∈ L₁ ∧ A ∈ L₂ := Iff.rfl

/-- Arbitrary intersection of a family of concrete logics on `P`. -/
instance instInfSet : InfSet (ConcreteLogic P) where
  sInf S := ⟨⋂ L ∈ S, (L : Set (Set P)), Set.mem_iInter₂.mpr fun L _ ↦ L.univ_mem,
    fun hA ↦ Set.mem_iInter₂.mpr fun L hL ↦ L.compl_mem (Set.mem_iInter₂.mp hA L hL),
    fun hA hB h ↦ Set.mem_iInter₂.mpr fun L hL ↦
      L.union_mem_of_disjoint (Set.mem_iInter₂.mp hA L hL) (Set.mem_iInter₂.mp hB L hL) h⟩

/-- Membership in the infimum `sInf S` of a set of concrete logics. -/
@[simp, grind =] theorem mem_sInf {S : Set (ConcreteLogic P)} {A : Set P} :
    A ∈ sInf S ↔ ∀ L ∈ S, A ∈ L := by rw [← SetLike.mem_coe]; exact Set.mem_iInter₂

end ClosureAndOrder

section InducedOrthomodularPoset

variable {P : Type*} {L : ConcreteLogic P}

/-- Set-inclusion partial order on elements of a concrete logic `L`. -/
instance instPartialOrderCoe (L : ConcreteLogic P) : PartialOrder L :=
  PartialOrder.lift Subtype.val Subtype.coe_injective

/-- Least element `⊥ = ∅` of a concrete logic `L`. -/
instance instBotCoe (L : ConcreteLogic P) : Bot L where bot := ⟨∅, L.empty_mem⟩

/-- Greatest element `⊤ = Set.univ` of a concrete logic `L`. -/
instance instTopCoe (L : ConcreteLogic P) : Top L where top := ⟨Set.univ, L.univ_mem⟩

/-- Set complementation `Aᶜ = Set.univ \ A` as an operation on a concrete logic `L`. -/
instance instComplCoe (L : ConcreteLogic P) : Compl L where
  compl A := ⟨(A : Set P)ᶜ, L.compl_mem A.2⟩

/-- Bounded-order structure `(∅, Set.univ)` on a concrete logic `L`. -/
instance instBoundedOrderCoe (L : ConcreteLogic P) : BoundedOrder L where
  top := ⊤
  le_top A := Set.subset_univ (A : Set P)
  bot := ⊥
  bot_le A := Set.empty_subset (A : Set P)

/-- Coercion of `⊥ : L` to `Set P` is `∅`. -/
@[simp, norm_cast] theorem coe_bot (L : ConcreteLogic P) : ((⊥ : L) : Set P) = ∅ := rfl

/-- Coercion of `⊤ : L` to `Set P` is `Set.univ`. -/
@[simp, norm_cast] theorem coe_top (L : ConcreteLogic P) : ((⊤ : L) : Set P) = Set.univ := rfl

/-- Coercion of `Aᶜ : L` to `Set P` is `(A : Set P)ᶜ`. -/
@[simp, norm_cast, grind =] theorem coe_compl (A : L) : ((Aᶜ : L) : Set P) = (A : Set P)ᶜ := rfl

/-- Set inclusion on coerced elements is equivalent to `≤` in `L`. -/
@[norm_cast, grind =] theorem coe_le_coe {A B : L} : (A : Set P) ⊆ B ↔ A ≤ B := Iff.rfl

/-- Comparison of subtype constructors in `L` reduces to set inclusion. -/
@[grind =] theorem mk_le_mk {A B : Set P} {hA : A ∈ L} {hB : B ∈ L} :
    (⟨A, hA⟩ : L) ≤ ⟨B, hB⟩ ↔ A ⊆ B := Iff.rfl

/-- Disjoint binary union `A ∪ B` of two disjoint elements `A, B` in a concrete logic `L`. -/
def disjointUnion (L : ConcreteLogic P) (A B : L) (h : Disjoint (A : Set P) B) : L :=
  ⟨(A : Set P) ∪ B, L.union_mem_of_disjoint A.2 B.2 h⟩

/-- Coercion of `L.disjointUnion A B h` to `Set P` is `(A : Set P) ∪ B`. -/
@[simp, norm_cast, grind =] theorem coe_disjointUnion (L : ConcreteLogic P) (A B : L)
    (h : Disjoint (A : Set P) B) :
    ((L.disjointUnion A B h : L) : Set P) = (A : Set P) ∪ B := by rfl

/-- Every concrete logic `(P, L)` is an `Orthoposet` under inclusion, `∅`, `Set.univ`, and `ᶜ`. -/
instance instOrthoposetCoe (L : ConcreteLogic P) : Orthoposet L where
  compl_compl A := Subtype.ext (_root_.compl_compl (A : Set P))
  compl_anti h := Set.compl_subset_compl.mpr h
  isGLB_compl A := ⟨by rintro X (rfl | rfl) <;> exact bot_le, fun Z hZ _ hp ↦
    hZ (Set.mem_insert_of_mem A rfl) hp (hZ (Set.mem_insert A {Aᶜ}) hp)⟩
  isLUB_compl A := ⟨by rintro X (rfl | rfl) <;> exact le_top, fun W hW ↦ by
    change (Set.univ : Set P) ⊆ W; rw [← Set.union_compl_self (A : Set P)]
    exact Set.union_subset (hW (Set.mem_insert A {Aᶜ})) (hW (Set.mem_insert_of_mem A rfl))⟩

/-- Orthogonality in a concrete logic coincides with inclusion in the set complement `A ⊆ Bᶜ`. -/
theorem orthogonal_iff_subset_compl {A B : L} :
    Orthogonal A B ↔ (A : Set P) ⊆ (B : Set P)ᶜ := orthogonal_iff A B

/-- Orthogonality in a concrete logic coincides with set-theoretic disjointness `Disjoint A B`. -/
@[grind =] theorem orthogonal_iff_disjoint {A B : L} :
    Orthogonal A B ↔ Disjoint (A : Set P) B :=
  orthogonal_iff_subset_compl.trans Set.subset_compl_iff_disjoint_right

/-- Orthogonality in a concrete logic coincides with empty intersection `A ∩ B = ∅`. -/
theorem orthogonal_iff_inter_eq_empty {A B : L} :
    Orthogonal A B ↔ (A : Set P) ∩ B = ∅ :=
  orthogonal_iff_disjoint.trans Set.disjoint_iff_inter_eq_empty

/-- Disjoint union `L.disjointUnion A B h` is the least upper bound of `{A, B}` in `L`. -/
theorem isLUB_disjointUnion (L : ConcreteLogic P) {A B : L} (h : Disjoint (A : Set P) B) :
    IsLUB {A, B} (L.disjointUnion A B h) :=
  ⟨by rintro X (rfl | rfl); exacts [Set.subset_union_left, Set.subset_union_right],
    fun _ hC ↦ Set.union_subset (hC (Set.mem_insert A {B})) (hC (Set.mem_insert_of_mem A rfl))⟩

/-- Every concrete logic `(P, L)` is an `OrthomodularPoset`, with orthogonal joins `A ∪ B` and
relative orthogonal differences `B \ A`. -/
instance instOrthomodularPosetCoe (L : ConcreteLogic P) : OrthomodularPoset L :=
  OrthomodularPoset.ofOrthogonalExists
    (fun h ↦ ⟨L.disjointUnion _ _ (orthogonal_iff_disjoint.mp h), L.isLUB_disjointUnion _⟩)
    (fun {A B} h ↦
      let D : L := ⟨(B : Set P) \ A, L.diff_mem_of_subset A.2 B.2 h⟩
      have hAD : Disjoint (A : Set P) D := disjoint_sdiff_self_right
      have heq : L.disjointUnion A D hAD = B :=
        Subtype.ext (by rw [coe_disjointUnion]; exact Set.union_sdiff_cancel h)
      ⟨D, orthogonal_iff_disjoint.mpr hAD, heq ▸ L.isLUB_disjointUnion hAD⟩)

/-- In a concrete logic `L`, `disjointUnion A B h` equals the abstract `orthJoin` of `A` and `B`. -/
theorem disjointUnion_eq_orthJoin (L : ConcreteLogic P) (A B : L) (h : Disjoint (A : Set P) B) :
    L.disjointUnion A B h = OrthomodularPoset.orthJoin (orthogonal_iff_disjoint.mpr h) :=
  OrthomodularPoset.eq_orthJoin_of_isLUB (orthogonal_iff_disjoint.mpr h) (L.isLUB_disjointUnion h)

/-- Underlying set of the orthogonal join `orthJoin h` in a concrete logic is `A ∪ B`. -/
@[simp, norm_cast, grind =] theorem coe_orthJoin {A B : L} (h : Orthoposet.Orthogonal A B) :
    ((OrthomodularPoset.orthJoin h : L) : Set P) = (A : Set P) ∪ B := by
  rw [← L.disjointUnion_eq_orthJoin A B (orthogonal_iff_disjoint.mp h), coe_disjointUnion]

/-- Underlying set of the relative orthogonal difference `orthDiff h` (`h : A ≤ B`) is `B \ A`. -/
@[simp, norm_cast, grind =] theorem coe_orthDiff {A B : L} (h : A ≤ B) :
    ((OrthomodularPoset.orthDiff h : L) : Set P) = (B : Set P) \ A := by
  let D : L := ⟨(B : Set P) \ A, L.diff_mem_of_subset A.2 B.2 h⟩
  have hAD : Disjoint (A : Set P) D := disjoint_sdiff_self_right
  have heq : L.disjointUnion A D hAD = B := Subtype.ext (Set.union_sdiff_cancel h)
  exact congrArg Subtype.val (OrthomodularPoset.eq_orthDiff_of_orthogonal_isLUB h
    (orthogonal_iff_disjoint.mpr hAD) (heq ▸ L.isLUB_disjointUnion hAD)).symm

end InducedOrthomodularPoset

end ConcreteLogic

namespace Orthoposet

/-- An abstract orthoposet `α` is set-representable if it is isomorphic as an orthoposet to a
concrete logic `(P, L)` in the same universe. -/
def IsSetRepresentable.{u} (α : Type u) [Orthoposet α] : Prop :=
  ∃ (P : Type u) (L : ConcreteLogic P), Nonempty (OrthoposetIso α L)

/-- Definitional equality unfolding `Orthoposet.IsSetRepresentable`. -/
lemma isSetRepresentable_def.{u} (α : Type u) [Orthoposet α] :
    IsSetRepresentable α = ∃ (P : Type u) (L : ConcreteLogic P), Nonempty (OrthoposetIso α L) :=
  by rfl

/-- Characterization of set-representability by orthoposet isomorphism to a concrete logic. -/
theorem isSetRepresentable_iff.{u} {α : Type u} [Orthoposet α] :
    IsSetRepresentable α ↔ ∃ (P : Type u) (L : ConcreteLogic P), Nonempty (OrthoposetIso α L) :=
  Iff.rfl

end Orthoposet

/-- Every concrete logic `(P, L)` is set-representable via `OrthoposetIso.refl L`. -/
theorem ConcreteLogic.isSetRepresentable.{u} {P : Type u} (L : ConcreteLogic P) :
    Orthoposet.IsSetRepresentable L := ⟨P, L, ⟨OrthoposetIso.refl L⟩⟩

/-- A bundled concrete morphism between concrete logics `(P₁, L₁)` and `(P₂, L₂)`: a map
`f : L₁ → L₂` preserving `⊤`, set complementation `ᶜ`, and disjoint binary unions. -/
structure ConcreteLogicHom {P₁ P₂ : Type*} (L₁ : ConcreteLogic P₁) (L₂ : ConcreteLogic P₂) where
  /-- Underlying map of the concrete morphism. -/
  toFun : L₁ → L₂
  /-- A concrete morphism maps `⊤` (`Set.univ`) to `⊤` (`Set.univ`). -/
  map_top' : toFun ⊤ = ⊤
  /-- A concrete morphism commutes with set complementation `ᶜ`. -/
  map_compl' : ∀ A : L₁, toFun Aᶜ = (toFun A)ᶜ
  /-- A concrete morphism preserves binary unions of disjoint subsets. -/
  map_disjoint_union' : ∀ {A B : L₁} (h : Disjoint (A : Set P₁) B),
    (toFun (L₁.disjointUnion A B h) : Set P₂) = (toFun A : Set P₂) ∪ (toFun B : Set P₂)

namespace ConcreteLogicHom

section Basic

variable {P₁ P₂ : Type*} {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂}

/-- `FunLike` coercion from bundled concrete morphisms to functions `L₁ → L₂`. -/
instance instFunLike : FunLike (ConcreteLogicHom L₁ L₂) L₁ L₂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for concrete morphisms. -/
@[ext] theorem ext {f g : ConcreteLogicHom L₁ L₂} (h : ∀ A : L₁, f A = g A) : f = g :=
  DFunLike.ext f g h

/-- Every concrete morphism maps `⊤` to `⊤`. -/
@[simp, grind =] theorem map_top (f : ConcreteLogicHom L₁ L₂) : f ⊤ = ⊤ := f.map_top'

/-- Every concrete morphism commutes with complementation `ᶜ`. -/
@[simp, grind =] theorem map_compl (f : ConcreteLogicHom L₁ L₂) (A : L₁) : f Aᶜ = (f A)ᶜ :=
  f.map_compl' A

/-- Every concrete morphism maps `⊥` (`∅`) to `⊥` (`∅`). -/
@[simp, grind =] theorem map_bot (f : ConcreteLogicHom L₁ L₂) : f ⊥ = ⊥ := by
  rw [← Orthoposet.compl_top, f.map_compl, f.map_top, Orthoposet.compl_top]

/-- Set-level evaluation of a concrete morphism on `⊤`. -/
theorem coe_map_top (f : ConcreteLogicHom L₁ L₂) : (f ⊤ : Set P₂) = Set.univ := by simp

/-- Set-level evaluation of a concrete morphism on `⊥`. -/
theorem coe_map_bot (f : ConcreteLogicHom L₁ L₂) : (f ⊥ : Set P₂) = ∅ := by simp

/-- Set-level evaluation of a concrete morphism on a complement `Aᶜ`. -/
theorem coe_map_compl (f : ConcreteLogicHom L₁ L₂) (A : L₁) :
    (f Aᶜ : Set P₂) = (f A : Set P₂)ᶜ := by simp

/-- Every concrete morphism maps disjoint binary unions to set-theoretic unions. -/
@[simp, grind =] theorem coe_map_disjointUnion (f : ConcreteLogicHom L₁ L₂) {A B : L₁}
    (h : Disjoint (A : Set P₁) B) :
    (f (L₁.disjointUnion A B h) : Set P₂) = (f A : Set P₂) ∪ (f B : Set P₂) :=
  f.map_disjoint_union' h

/-- Every concrete morphism preserves disjointness of subsets via `Bᶜ = A ∪ (Bᶜ \ A)`. -/
theorem map_disjoint (f : ConcreteLogicHom L₁ L₂) {A B : L₁} (h : Disjoint (A : Set P₁) B) :
    Disjoint (f A : Set P₂) (f B) := by
  have hABc : (A : Set P₁) ⊆ (B : Set P₁)ᶜ := Set.subset_compl_iff_disjoint_right.mpr h
  let D : L₁ := ⟨(B : Set P₁)ᶜ \ A, L₁.diff_mem_of_subset A.2 (Bᶜ).2 hABc⟩
  have hAD : Disjoint (A : Set P₁) D := disjoint_sdiff_self_right
  have hunion : L₁.disjointUnion A D hAD = Bᶜ := Subtype.ext (Set.union_sdiff_cancel hABc)
  have hcompl : (f B : Set P₂)ᶜ = (f A : Set P₂) ∪ (f D : Set P₂) := by
    rw [← ConcreteLogic.coe_compl, ← f.map_compl, ← hunion, f.coe_map_disjointUnion]
  exact Set.subset_compl_iff_disjoint_right.mp (hcompl ▸ Set.subset_union_left)

private lemma map_disjointUnion (f : ConcreteLogicHom L₁ L₂) {A B : L₁}
    (h : Disjoint (A : Set P₁) B) :
    f (L₁.disjointUnion A B h) = L₂.disjointUnion (f A) (f B) (f.map_disjoint h) :=
  Subtype.ext (f.coe_map_disjointUnion h)

/-- Every concrete morphism induces an `OrthoposetHom` on the underlying orthomodular posets. -/
@[expose] def toOrthoposetHom (f : ConcreteLogicHom L₁ L₂) : OrthoposetHom L₁ L₂ where
  toFun := f
  monotone' A B hAB := by
    have hdisj : Disjoint (A : Set P₁) (Bᶜ : L₁) :=
      L₁.orthogonal_iff_disjoint.mp (by simpa [Orthoposet.orthogonal_iff] using hAB)
    have hdisj' : Disjoint (f A : Set P₂) (f B : Set P₂)ᶜ := by
      simpa only [f.map_compl, ConcreteLogic.coe_compl] using f.map_disjoint hdisj
    have hsub : (f A : Set P₂) ⊆ ((f B : Set P₂)ᶜ)ᶜ :=
      Set.subset_compl_iff_disjoint_right.mpr hdisj'
    rwa [_root_.compl_compl] at hsub
  map_top' := f.map_top
  map_compl' := f.map_compl
  map_orthogonal_isLUB' {A B C} hAB hC := by
    have hdisj : Disjoint (A : Set P₁) B := L₁.orthogonal_iff_disjoint.mp hAB
    have hCeq : C = L₁.disjointUnion A B hdisj :=
      (OrthomodularPoset.eq_orthJoin_of_isLUB hAB hC).trans
        (L₁.disjointUnion_eq_orthJoin A B hdisj).symm
    have hforb : Orthogonal (f A) (f B) :=
      L₂.orthogonal_iff_disjoint.mpr (f.map_disjoint hdisj)
    have hfC : f C = OrthomodularPoset.orthJoin hforb := Subtype.ext <| by
      rw [hCeq, f.coe_map_disjointUnion hdisj, ConcreteLogic.coe_orthJoin]
    exact hfC ▸ OrthomodularPoset.isLUB_orthJoin hforb

/-- Pointwise evaluation of `ConcreteLogicHom.toOrthoposetHom`. -/
@[simp, grind =] theorem toOrthoposetHom_apply (f : ConcreteLogicHom L₁ L₂) (A : L₁) :
    f.toOrthoposetHom A = f A := by rfl

/-- Every abstract `OrthoposetHom` between concrete logics is a concrete morphism. -/
def ofOrthoposetHom (g : OrthoposetHom L₁ L₂) : ConcreteLogicHom L₁ L₂ where
  toFun := g
  map_top' := g.map_top
  map_compl' := g.map_compl
  map_disjoint_union' {A B} h := by
    rw [L₁.disjointUnion_eq_orthJoin A B h, g.map_orthJoin (L₁.orthogonal_iff_disjoint.mpr h),
      ConcreteLogic.coe_orthJoin]

/-- Pointwise evaluation of `ConcreteLogicHom.ofOrthoposetHom`. -/
@[simp, grind =] theorem ofOrthoposetHom_apply (g : OrthoposetHom L₁ L₂) (A : L₁) :
    ofOrthoposetHom g A = g A := by rfl

/-- Bijection between concrete morphisms and abstract orthoposet morphisms on concrete logics. -/
def equivOrthoposetHom : ConcreteLogicHom L₁ L₂ ≃ OrthoposetHom L₁ L₂ :=
  ⟨toOrthoposetHom, ofOrthoposetHom, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩

/-- Forward evaluation of `ConcreteLogicHom.equivOrthoposetHom`. -/
@[simp, grind =] theorem equivOrthoposetHom_apply (f : ConcreteLogicHom L₁ L₂) :
    equivOrthoposetHom f = f.toOrthoposetHom := by rfl

/-- Inverse evaluation of `ConcreteLogicHom.equivOrthoposetHom`. -/
@[simp, grind =] theorem equivOrthoposetHom_symm_apply (g : OrthoposetHom L₁ L₂) :
    equivOrthoposetHom.symm g = ofOrthoposetHom g := by rfl

/-- Every concrete morphism preserves set inclusion (`Monotone`). -/
theorem mono (f : ConcreteLogicHom L₁ L₂) : Monotone f := f.toOrthoposetHom.mono

/-- Every concrete morphism preserves set differences `B \ A` of nested pairs `A ≤ B`. -/
theorem coe_map_diff_of_le (f : ConcreteLogicHom L₁ L₂) {A B : L₁} (h : A ≤ B) :
    ((f ⟨(B : Set P₁) \ A, L₁.diff_mem_of_subset A.2 B.2 h⟩ : L₂) : Set P₂) =
      (f B : Set P₂) \ (f A : Set P₂) := by
  have hdiff : (⟨(B : Set P₁) \ A, L₁.diff_mem_of_subset A.2 B.2 h⟩ : L₁) =
      OrthomodularPoset.orthDiff h := Subtype.ext (ConcreteLogic.coe_orthDiff h).symm
  rw [hdiff, ← f.toOrthoposetHom_apply, f.toOrthoposetHom.map_orthDiff h,
    ConcreteLogic.coe_orthDiff]
  rfl

/-- Preimage concrete morphism `φ^* : A ↦ φ ⁻¹' A` induced by a point map `φ : P₂ → P₁`. -/
def comap (φ : P₂ → P₁) (hφ : ∀ ⦃A : Set P₁⦄, A ∈ L₁ → φ ⁻¹' A ∈ L₂) : ConcreteLogicHom L₁ L₂ :=
  ⟨fun A ↦ ⟨φ ⁻¹' (A : Set P₁), hφ A.2⟩, Subtype.ext Set.preimage_univ,
    fun A ↦ Subtype.ext (Set.preimage_compl (s := (A : Set P₁))), fun _ ↦ Set.preimage_union⟩

/-- Set-level evaluation of the preimage concrete morphism `ConcreteLogicHom.comap`. -/
@[simp, norm_cast, grind =] theorem coe_comap_apply (φ : P₂ → P₁)
    (hφ : ∀ ⦃A : Set P₁⦄, A ∈ L₁ → φ ⁻¹' A ∈ L₂) (A : L₁) :
    (comap φ hφ A : Set P₂) = φ ⁻¹' (A : Set P₁) := by rfl

end Basic

section Category

variable {P₁ P₂ P₃ P₄ : Type*} {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂}
  {L₃ : ConcreteLogic P₃} {L₄ : ConcreteLogic P₄}

variable (L₁) in
/-- Identity concrete morphism on a concrete logic `L₁`. -/
protected def id : ConcreteLogicHom L₁ L₁ := ⟨fun A ↦ A, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Pointwise evaluation of the identity concrete morphism. -/
@[simp, grind =] theorem id_apply (A : L₁) : ConcreteLogicHom.id L₁ A = A := by rfl

/-- Composition of concrete morphisms. -/
def comp (f : ConcreteLogicHom L₂ L₃) (g : ConcreteLogicHom L₁ L₂) : ConcreteLogicHom L₁ L₃ :=
  ⟨fun A ↦ f (g A), by rw [g.map_top, f.map_top], fun A ↦ by rw [g.map_compl, f.map_compl],
    fun h ↦ by rw [map_disjointUnion g h, f.coe_map_disjointUnion]⟩

/-- Pointwise evaluation of composed concrete morphisms. -/
@[simp, grind =] theorem comp_apply (f : ConcreteLogicHom L₂ L₃) (g : ConcreteLogicHom L₁ L₂)
    (A : L₁) : (f.comp g) A = f (g A) := by rfl

/-- Right-identity law for composition of concrete morphisms. -/
@[simp, grind =] theorem comp_id (f : ConcreteLogicHom L₁ L₂) :
    f.comp (ConcreteLogicHom.id L₁) = f := by ext; rfl

/-- Left-identity law for composition of concrete morphisms. -/
@[simp, grind =] theorem id_comp (f : ConcreteLogicHom L₁ L₂) :
    (ConcreteLogicHom.id L₂).comp f = f := by ext; rfl

/-- Associativity of composition of concrete morphisms. -/
theorem comp_assoc (f : ConcreteLogicHom L₃ L₄) (g : ConcreteLogicHom L₂ L₃)
    (h : ConcreteLogicHom L₁ L₂) : (f.comp g).comp h = f.comp (g.comp h) := by rfl

end Category

end ConcreteLogicHom

/-- A bundled concrete isomorphism between concrete logics `(P₁, L₁)` and `(P₂, L₂)`: a pair of
mutually inverse concrete morphisms. -/
structure ConcreteLogicIso {P₁ P₂ : Type*} (L₁ : ConcreteLogic P₁) (L₂ : ConcreteLogic P₂) where
  /-- Forward concrete morphism of the isomorphism. -/
  toHom : ConcreteLogicHom L₁ L₂
  /-- Inverse concrete morphism of the isomorphism. -/
  invHom : ConcreteLogicHom L₂ L₁
  /-- Left-inverse law `invHom (toHom A) = A`. -/
  left_inv : Function.LeftInverse invHom toHom
  /-- Right-inverse law `toHom (invHom B) = B`. -/
  right_inv : Function.RightInverse invHom toHom

namespace ConcreteLogicIso

variable {P₁ P₂ P₃ : Type*} {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂}
  {L₃ : ConcreteLogic P₃}

/-- `EquivLike` instance equipping `ConcreteLogicIso L₁ L₂` with coercion to bijections. -/
instance instEquivLike : EquivLike (ConcreteLogicIso L₁ L₂) L₁ L₂ where
  coe e := e.toHom
  inv e := e.invHom
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁; cases e₂; congr
    · exact DFunLike.coe_injective h₁
    · exact DFunLike.coe_injective h₂

/-- Extensionality for concrete isomorphisms. -/
@[ext] theorem ext {e₁ e₂ : ConcreteLogicIso L₁ L₂} (h : ∀ A : L₁, e₁ A = e₂ A) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Applying `e.toHom` agrees with applying `e`. -/
@[simp, grind =] theorem toHom_apply (e : ConcreteLogicIso L₁ L₂) (A : L₁) :
    e.toHom A = e A := by rfl

variable (L₁) in
/-- Identity concrete isomorphism on a concrete logic `L₁`. -/
def refl : ConcreteLogicIso L₁ L₁ := ⟨.id L₁, .id L₁, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Pointwise evaluation of `ConcreteLogicIso.refl`. -/
@[simp, grind =] theorem refl_apply (A : L₁) : refl L₁ A = A := by rfl

/-- Inverse of a concrete isomorphism. -/
def symm (e : ConcreteLogicIso L₁ L₂) : ConcreteLogicIso L₂ L₁ :=
  ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

/-- Applying `e.invHom` agrees with applying `e.symm`. -/
@[simp, grind =] theorem invHom_apply (e : ConcreteLogicIso L₁ L₂) (B : L₂) :
    e.invHom B = e.symm B := by rfl

/-- Left-inverse cancellation `e.symm (e A) = A`. -/
@[simp, grind =] theorem symm_apply_apply (e : ConcreteLogicIso L₁ L₂) (A : L₁) :
    e.symm (e A) = A := e.left_inv A

/-- Right-inverse cancellation `e (e.symm B) = B`. -/
@[simp, grind =] theorem apply_symm_apply (e : ConcreteLogicIso L₁ L₂) (B : L₂) :
    e (e.symm B) = B := e.right_inv B

/-- Double symmetry `e.symm.symm = e` for concrete isomorphisms. -/
@[simp, grind =] theorem symm_symm (e : ConcreteLogicIso L₁ L₂) : e.symm.symm = e := by rfl

/-- Transitive composition of concrete isomorphisms. -/
def trans (e₁ : ConcreteLogicIso L₁ L₂) (e₂ : ConcreteLogicIso L₂ L₃) : ConcreteLogicIso L₁ L₃ :=
  ⟨e₂.toHom.comp e₁.toHom, e₁.invHom.comp e₂.invHom,
    fun _ ↦ by simp [ConcreteLogicHom.comp_apply], fun _ ↦ by simp [ConcreteLogicHom.comp_apply]⟩

/-- Pointwise evaluation of `ConcreteLogicIso.trans`. -/
@[simp, grind =] theorem trans_apply (e₁ : ConcreteLogicIso L₁ L₂) (e₂ : ConcreteLogicIso L₂ L₃)
    (A : L₁) : (e₁.trans e₂) A = e₂ (e₁ A) := by rfl

/-- Underlying bijection `L₁ ≃ L₂` of a concrete isomorphism. -/
def toEquiv (e : ConcreteLogicIso L₁ L₂) : L₁ ≃ L₂ := ⟨e, e.symm, e.left_inv, e.right_inv⟩

/-- Pointwise evaluation of `ConcreteLogicIso.toEquiv`. -/
@[simp, grind =] theorem toEquiv_apply (e : ConcreteLogicIso L₁ L₂) (A : L₁) :
    e.toEquiv A = e A := by rfl

/-- Every concrete isomorphism maps `⊤` to `⊤`. -/
@[simp, grind =] theorem map_top (e : ConcreteLogicIso L₁ L₂) : e ⊤ = ⊤ := e.toHom.map_top

/-- Every concrete isomorphism maps `⊥` to `⊥`. -/
@[simp, grind =] theorem map_bot (e : ConcreteLogicIso L₁ L₂) : e ⊥ = ⊥ := e.toHom.map_bot

/-- Every concrete isomorphism commutes with complementation `ᶜ`. -/
@[simp, grind =] theorem map_compl (e : ConcreteLogicIso L₁ L₂) (A : L₁) : e Aᶜ = (e A)ᶜ :=
  e.toHom.map_compl A

/-- Every concrete isomorphism induces an `OrthoposetIso` between the underlying posets. -/
@[expose] def toOrthoposetIso (e : ConcreteLogicIso L₁ L₂) : OrthoposetIso L₁ L₂ :=
  ⟨e.toHom.toOrthoposetHom, e.invHom.toOrthoposetHom, e.left_inv, e.right_inv⟩

/-- Pointwise evaluation of `ConcreteLogicIso.toOrthoposetIso`. -/
@[simp, grind =] theorem toOrthoposetIso_apply (e : ConcreteLogicIso L₁ L₂) (A : L₁) :
    e.toOrthoposetIso A = e A := by rfl

/-- Every abstract `OrthoposetIso` between concrete logics is a concrete isomorphism. -/
def ofOrthoposetIso (e : OrthoposetIso L₁ L₂) : ConcreteLogicIso L₁ L₂ :=
  ⟨.ofOrthoposetHom e.toHom, .ofOrthoposetHom e.invHom, e.left_inv, e.right_inv⟩

/-- Pointwise evaluation of `ConcreteLogicIso.ofOrthoposetIso`. -/
@[simp, grind =] theorem ofOrthoposetIso_apply (e : OrthoposetIso L₁ L₂) (A : L₁) :
    ofOrthoposetIso e A = e A := by rfl

/-- Bijection between concrete isomorphisms and abstract orthoposet isomorphisms. -/
def equivOrthoposetIso : ConcreteLogicIso L₁ L₂ ≃ OrthoposetIso L₁ L₂ :=
  ⟨toOrthoposetIso, ofOrthoposetIso, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩

/-- Forward evaluation of `ConcreteLogicIso.equivOrthoposetIso`. -/
@[simp, grind =] theorem equivOrthoposetIso_apply (e : ConcreteLogicIso L₁ L₂) :
    equivOrthoposetIso e = e.toOrthoposetIso := by rfl

/-- Inverse evaluation of `ConcreteLogicIso.equivOrthoposetIso`. -/
@[simp, grind =] theorem equivOrthoposetIso_symm_apply (e : OrthoposetIso L₁ L₂) :
    equivOrthoposetIso.symm e = ofOrthoposetIso e := by rfl

/-- Every concrete isomorphism reflects and preserves set inclusion. -/
@[simp, grind =] theorem map_le_map_iff (e : ConcreteLogicIso L₁ L₂) {A B : L₁} :
    e A ≤ e B ↔ A ≤ B := e.toOrthoposetIso.map_le_map_iff

/-- Underlying order isomorphism `L₁ ≃o L₂` of a concrete isomorphism. -/
@[expose] def toOrderIso (e : ConcreteLogicIso L₁ L₂) : L₁ ≃o L₂ := e.toOrthoposetIso.toOrderIso

/-- Pointwise evaluation of `ConcreteLogicIso.toOrderIso`. -/
@[simp, grind =] theorem toOrderIso_apply (e : ConcreteLogicIso L₁ L₂) (A : L₁) :
    e.toOrderIso A = e A := by rfl

/-- Any complement-preserving order isomorphism `L₁ ≃o L₂` is a concrete isomorphism. -/
def ofOrderIsoCompl (e : L₁ ≃o L₂) (hc : ∀ A : L₁, e Aᶜ = (e A)ᶜ) : ConcreteLogicIso L₁ L₂ :=
  ofOrthoposetIso (OrthoposetIso.ofOrderIsoCompl e hc)

/-- Pointwise evaluation of `ConcreteLogicIso.ofOrderIsoCompl`. -/
@[simp, grind =] theorem ofOrderIsoCompl_apply (e : L₁ ≃o L₂) (hc : ∀ A : L₁, e Aᶜ = (e A)ᶜ)
    (A : L₁) : ofOrderIsoCompl e hc A = e A := by
  simp [ofOrderIsoCompl]

/-- Inverse evaluation of `ConcreteLogicIso.ofOrderIsoCompl`. -/
@[simp, grind =] theorem ofOrderIsoCompl_symm_apply (e : L₁ ≃o L₂) (hc : ∀ A : L₁, e Aᶜ = (e A)ᶜ)
    (B : L₂) : (ofOrderIsoCompl e hc).symm B = e.symm B := by
  rw [← invHom_apply]
  simp [ofOrderIsoCompl, ofOrthoposetIso]

/-- Converting `ofOrderIsoCompl e hc` to an `OrderIso` recovers `e`. -/
@[simp, grind =] theorem toOrderIso_ofOrderIsoCompl (e : L₁ ≃o L₂) (hc : ∀ A : L₁, e Aᶜ = (e A)ᶜ) :
    (ofOrderIsoCompl e hc).toOrderIso = e := by ext A; simp

/-- Rebuilding a `ConcreteLogicIso` from `e.toOrderIso` recovers `e`. -/
@[simp, grind =] theorem ofOrderIsoCompl_toOrderIso (e : ConcreteLogicIso L₁ L₂) :
    ofOrderIsoCompl e.toOrderIso e.map_compl = e :=
  ext fun A ↦ (ofOrderIsoCompl_apply _ _ A).trans (toOrderIso_apply e A)

end ConcreteLogicIso

namespace ConcreteLogic

section StatesAndDirac

variable {P : Type*} {L : ConcreteLogic P}

/-- Construct an `Orthoposet.TwoValuedState L` from `{0, 1}`-valued additivity on disjoint unions
and normalization `toFun ⊤ = 1`. -/
def mkTwoValuedState (L : ConcreteLogic P) (toFun : L → ℕ)
    (h01 : ∀ A : L, toFun A = 0 ∨ toFun A = 1) (htop : toFun ⊤ = 1)
    (hadd : ∀ {A B : L} (h : Disjoint (A : Set P) B),
      toFun (L.disjointUnion A B h) = toFun A + toFun B) :
    Orthoposet.TwoValuedState L where
  toFun := toFun
  apply_eq_zero_or_one' := h01
  map_top' := htop
  monotone' A B hAB := by
    let D : L := ⟨(B : Set P) \ A, L.diff_mem_of_subset A.2 B.2 hAB⟩
    have hAD : Disjoint (A : Set P) D := disjoint_sdiff_self_right
    have heq : L.disjointUnion A D hAD = B :=
      Subtype.ext (by rw [coe_disjointUnion]; exact Set.union_sdiff_cancel hAB)
    have hsum := hadd hAD
    rw [heq] at hsum
    omega
  map_orthogonal_isLUB' {A B C} hAB hC := by
    have hdisj : Disjoint (A : Set P) B := L.orthogonal_iff_disjoint.mp hAB
    rw [(OrthomodularPoset.eq_orthJoin_of_isLUB hAB hC).trans
      (L.disjointUnion_eq_orthJoin A B hdisj).symm, hadd hdisj]

/-- Pointwise evaluation of `ConcreteLogic.mkTwoValuedState`. -/
@[simp, grind =] theorem mkTwoValuedState_apply (L : ConcreteLogic P) (toFun : L → ℕ)
    (h01 : ∀ A : L, toFun A = 0 ∨ toFun A = 1) (htop : toFun ⊤ = 1)
    (hadd : ∀ {A B : L} (h : Disjoint (A : Set P) B),
      toFun (L.disjointUnion A B h) = toFun A + toFun B) (A : L) :
    L.mkTwoValuedState toFun h01 htop hadd A = toFun A := by rfl

/-- Concrete and abstract `{0, 1}`-valued states on `(P, L)` coincide identically. -/
theorem isTwoValuedState_iff (L : ConcreteLogic P) (f : L → ℕ) :
    (∃ s : Orthoposet.TwoValuedState L, ⇑s = f) ↔
      (∀ A : L, f A = 0 ∨ f A = 1) ∧ f ⊤ = 1 ∧
        ∀ ⦃A B : L⦄ (h : Disjoint (A : Set P) B), f (L.disjointUnion A B h) = f A + f B := by
  refine ⟨?_, fun ⟨h01, htop, hadd⟩ ↦ ⟨L.mkTwoValuedState f h01 htop (fun h ↦ hadd h), rfl⟩⟩
  rintro ⟨s, rfl⟩
  exact ⟨s.apply_eq_zero_or_one, s.map_top, fun A B h ↦ by
    rw [L.disjointUnion_eq_orthJoin A B h, s.map_orthJoin]⟩

/-- The Dirac point state `δ_p` concentrated at `p : P` on a concrete logic `L`. -/
noncomputable def diracState (L : ConcreteLogic P) (p : P) : Orthoposet.TwoValuedState L :=
  L.mkTwoValuedState (fun A ↦ by classical exact if p ∈ (A : Set P) then 1 else 0)
    (fun A ↦ by classical by_cases hp : p ∈ (A : Set P) <;> simp [hp]) (by simp)
    fun {A B} h ↦ by
      classical
      have hnot : ¬ (p ∈ (A : Set P) ∧ p ∈ (B : Set P)) :=
        fun ⟨ha, hb⟩ ↦ Set.disjoint_left.mp h ha hb
      by_cases ha : p ∈ (A : Set P) <;> by_cases hb : p ∈ (B : Set P) <;>
        simp [coe_disjointUnion, ha, hb] at hnot ⊢

/-- Pointwise evaluation formula for `ConcreteLogic.diracState`. -/
theorem diracState_apply (L : ConcreteLogic P) (p : P) (A : L) :
    L.diracState p A = @ite _ (p ∈ (A : Set P)) (Classical.propDecidable _) 1 0 := by rfl

/-- The Dirac point state `δ_p` assigns `1` to `A` if and only if `p ∈ A`. -/
@[simp, grind =] theorem diracState_eq_one_iff {p : P} {A : L} :
    L.diracState p A = 1 ↔ p ∈ (A : Set P) := by
  rw [diracState_apply]; classical by_cases hp : p ∈ (A : Set P) <;> simp [hp]

/-- The Dirac point state `δ_p` assigns `0` to `A` if and only if `p ∉ A`. -/
@[simp, grind =] theorem diracState_eq_zero_iff {p : P} {A : L} :
    L.diracState p A = 0 ↔ p ∉ (A : Set P) := by
  rw [diracState_apply]; classical by_cases hp : p ∈ (A : Set P) <;> simp [hp]

/-- Evaluation of `diracState p A` when `p ∈ A`. -/
theorem diracState_apply_of_mem {p : P} {A : L} (hp : p ∈ (A : Set P)) : L.diracState p A = 1 :=
  diracState_eq_one_iff.mpr hp

/-- Evaluation of `diracState p A` when `p ∉ A`. -/
theorem diracState_apply_of_notMem {p : P} {A : L} (hp : p ∉ (A : Set P)) : L.diracState p A = 0 :=
  diracState_eq_zero_iff.mpr hp

/-- A two-valued state `s` on `(P, L)` is a Dirac state if `s = L.diracState p` for some `p : P`. -/
def IsDiracState (L : ConcreteLogic P) (s : Orthoposet.TwoValuedState L) : Prop :=
  ∃ p : P, s = L.diracState p

/-- Definitional equality unfolding `ConcreteLogic.IsDiracState`. -/
lemma isDiracState_def (L : ConcreteLogic P) (s : Orthoposet.TwoValuedState L) :
    L.IsDiracState s = (∃ p : P, s = L.diracState p) := by rfl

/-- Characterization of `ConcreteLogic.IsDiracState` by existence of a representing point. -/
@[grind =] theorem isDiracState_iff {s : Orthoposet.TwoValuedState L} :
    L.IsDiracState s ↔ ∃ p : P, s = L.diracState p := Iff.rfl

/-- Every Dirac point state `L.diracState p` satisfies `L.IsDiracState`. -/
theorem isDiracState_diracState (L : ConcreteLogic P) (p : P) : L.IsDiracState (L.diracState p) :=
  ⟨p, rfl⟩

/-- A two-valued state `s` on `L` is a Dirac state iff its `{A | s A = 1}` support is `{A | p ∈ A}`
for some point `p : P`. -/
theorem isDiracState_iff_exists_eq_one_iff {s : Orthoposet.TwoValuedState L} :
    L.IsDiracState s ↔ ∃ p : P, ∀ A : L, s A = 1 ↔ p ∈ (A : Set P) := by
  rw [isDiracState_iff]
  refine exists_congr fun p ↦ ⟨fun h A ↦ by rw [h, diracState_eq_one_iff], fun h ↦ ?_⟩
  apply Orthoposet.TwoValuedState.ext_eq_one; intro A; rw [h A, diracState_eq_one_iff]

/-- Whenever `A, B : L` satisfy `¬ ((A : Set P) ⊆ B)`, some Dirac point state separates `A` and
`B`. -/
theorem exists_diracState_eq_one_eq_zero_of_not_subset {A B : L} (h : ¬ ((A : Set P) ⊆ B)) :
    ∃ p : P, L.diracState p A = 1 ∧ L.diracState p B = 0 := by
  obtain ⟨p, hpA, hpB⟩ := Set.not_subset.mp h
  exact ⟨p, L.diracState_apply_of_mem hpA, L.diracState_apply_of_notMem hpB⟩

end StatesAndDirac

section SpecialClasses

variable {P : Type*} {L : ConcreteLogic P}

/-- A concrete logic `(P, L)` is lattice-ordered if every pair of elements in `L` admits both a
least upper bound and a greatest lower bound in `(L, ⊆)`. -/
@[expose] def IsLatticeOrdered (L : ConcreteLogic P) : Prop :=
  ∀ A B : L, (∃ C : L, IsLUB {A, B} C) ∧ (∃ D : L, IsGLB {A, B} D)

/-- Definitional equality unfolding `ConcreteLogic.IsLatticeOrdered`. -/
lemma isLatticeOrdered_def (L : ConcreteLogic P) :
    L.IsLatticeOrdered = ∀ A B : L, (∃ C : L, IsLUB {A, B} C) ∧ (∃ D : L, IsGLB {A, B} D) :=
  by rfl

/-- Characterization of `ConcreteLogic.IsLatticeOrdered`. -/
@[grind =] lemma isLatticeOrdered_iff :
    L.IsLatticeOrdered ↔ ∀ A B : L, (∃ C : L, IsLUB {A, B} C) ∧ (∃ D : L, IsGLB {A, B} D) :=
  Iff.rfl

/-- A concrete logic is lattice-ordered iff every pair admits a binary supremum in `(L, ⊆)`. -/
theorem isLatticeOrdered_iff_exists_isLUB :
    L.IsLatticeOrdered ↔ ∀ A B : L, ∃ C : L, IsLUB {A, B} C := by
  refine ⟨fun h A B ↦ (h A B).1, fun hsup A B ↦ ⟨hsup A B, ?_⟩⟩
  obtain ⟨C, hC⟩ := hsup Aᶜ Bᶜ
  have hglb := (Orthoposet.isGLB_pair_compl_iff_isLUB (x := Aᶜ) (y := Bᶜ) (z := Cᶜ)).mpr (by
    simpa only [Orthoposet.compl_compl] using hC)
  exact ⟨Cᶜ, by simpa only [Orthoposet.compl_compl] using hglb⟩

/-- Every lattice-ordered concrete logic upgrades canonically to a `ComplOrthomodularLattice`. -/
@[instance_reducible, expose]
noncomputable def toComplOrthomodularLattice (h : L.IsLatticeOrdered) :
    ComplOrthomodularLattice L :=
  OrthomodularPoset.toComplOrthomodularLatticeOfExistsIsLUB fun A B ↦ (h A B).1

/-- Any least upper bound `C` of `{A, B}` in `(L, ⊆)` contains the set-theoretic union `A ∪ B`. -/
theorem union_subset_of_isLUB {A B C : L} (hC : IsLUB {A, B} C) : (A : Set P) ∪ B ⊆ C :=
  Set.union_subset (hC.1 (Set.mem_insert A {B})) (hC.1 (Set.mem_insert_of_mem A rfl))

/-- Any greatest lower bound `D` of `{A, B}` in `(L, ⊆)` lies in the intersection `A ∩ B`. -/
theorem subset_inter_of_isGLB {A B D : L} (hD : IsGLB {A, B} D) : (D : Set P) ⊆ (A : Set P) ∩ B :=
  Set.subset_inter (hD.1 (Set.mem_insert A {B})) (hD.1 (Set.mem_insert_of_mem A rfl))

/-- A concrete logic `(P, L)` is symmetric-difference-closed if `symmDiff A B ∈ L` for all
`A, B ∈ L`. -/
def IsSymmDiffClosed (L : ConcreteLogic P) : Prop :=
  ∀ ⦃A B : Set P⦄, A ∈ L → B ∈ L → symmDiff A B ∈ L

/-- Definitional equality unfolding `ConcreteLogic.IsSymmDiffClosed`. -/
lemma isSymmDiffClosed_def (L : ConcreteLogic P) :
    L.IsSymmDiffClosed = ∀ ⦃A B : Set P⦄, A ∈ L → B ∈ L → symmDiff A B ∈ L := by rfl

/-- Characterization of `ConcreteLogic.IsSymmDiffClosed`. -/
@[grind =] lemma isSymmDiffClosed_iff :
    L.IsSymmDiffClosed ↔ ∀ ⦃A B : Set P⦄, A ∈ L → B ∈ L → symmDiff A B ∈ L := Iff.rfl

/-- Bundled symmetric-difference operation on a symmetric-difference-closed concrete logic. -/
def symmDiffElem (h : L.IsSymmDiffClosed) (A B : L) : L := ⟨symmDiff (A : Set P) B, h A.2 B.2⟩

/-- Coercion of `L.symmDiffElem h A B` to `Set P` is `symmDiff (A : Set P) B`. -/
@[simp, norm_cast, grind =] theorem coe_symmDiffElem (h : L.IsSymmDiffClosed) (A B : L) :
    ((L.symmDiffElem h A B : L) : Set P) = symmDiff (A : Set P) B := by rfl

/-- A concrete logic `(P, L)` is a concrete Boolean set-algebra if it is closed under set-theoretic
binary unions `∪` and intersections `∩`. -/
@[expose] def IsBooleanSetAlgebra (L : ConcreteLogic P) : Prop :=
  ∀ ⦃A B : Set P⦄, A ∈ L → B ∈ L → A ∪ B ∈ L ∧ A ∩ B ∈ L

/-- Definitional equality unfolding `ConcreteLogic.IsBooleanSetAlgebra`. -/
lemma isBooleanSetAlgebra_def (L : ConcreteLogic P) :
    L.IsBooleanSetAlgebra = ∀ ⦃A B : Set P⦄, A ∈ L → B ∈ L → A ∪ B ∈ L ∧ A ∩ B ∈ L := by rfl

/-- Characterization of `ConcreteLogic.IsBooleanSetAlgebra`. -/
@[grind =] lemma isBooleanSetAlgebra_iff :
    L.IsBooleanSetAlgebra ↔ ∀ ⦃A B : Set P⦄, A ∈ L → B ∈ L → A ∪ B ∈ L ∧ A ∩ B ∈ L := Iff.rfl

/-- De Morgan criterion: `L.IsBooleanSetAlgebra` holds iff `L` is closed under binary unions `∪`. -/
theorem isBooleanSetAlgebra_iff_union_mem :
    L.IsBooleanSetAlgebra ↔ ∀ ⦃A B : Set P⦄, A ∈ L → B ∈ L → A ∪ B ∈ L := by
  refine ⟨fun h _ _ hA hB ↦ (h hA hB).1, fun hunion A B hA hB ↦ ⟨hunion hA hB, ?_⟩⟩
  simpa only [Set.compl_union, _root_.compl_compl] using
    L.compl_mem (hunion (L.compl_mem hA) (L.compl_mem hB))

/-- De Morgan criterion: `L.IsBooleanSetAlgebra` holds iff `L` is closed under intersections `∩`. -/
theorem isBooleanSetAlgebra_iff_inter_mem :
    L.IsBooleanSetAlgebra ↔ ∀ ⦃A B : Set P⦄, A ∈ L → B ∈ L → A ∩ B ∈ L := by
  refine ⟨fun h _ _ hA hB ↦ (h hA hB).2, fun hinter A B hA hB ↦ ⟨?_, hinter hA hB⟩⟩
  simpa only [Set.compl_inter, _root_.compl_compl] using
    L.compl_mem (hinter (L.compl_mem hA) (L.compl_mem hB))

end SpecialClasses

end ConcreteLogic

/-- Every `BooleanSubalgebra (Set P)` is canonically a `ConcreteLogic P`. -/
def BooleanSubalgebra.toConcreteLogic {P : Type*} (B : _root_.BooleanSubalgebra (Set P)) :
    ConcreteLogic P := ⟨B, B.top_mem, fun hA ↦ B.compl_mem hA, fun hA hB _ ↦ B.sup_mem hA hB⟩

/-- Membership in `BooleanSubalgebra.toConcreteLogic`. -/
@[simp, grind =] theorem BooleanSubalgebra.mem_toConcreteLogic {P : Type*}
    (B : _root_.BooleanSubalgebra (Set P)) {A : Set P} :
    A ∈ BooleanSubalgebra.toConcreteLogic B ↔ A ∈ B := Iff.rfl

namespace ConcreteLogic

section BooleanSetAlgebra

variable {P : Type*} {L : ConcreteLogic P}

/-- The concrete logic underlying any `BooleanSubalgebra (Set P)` is a Boolean set-algebra. -/
theorem isBooleanSetAlgebra_toConcreteLogic (B : _root_.BooleanSubalgebra (Set P)) :
    (BooleanSubalgebra.toConcreteLogic B).IsBooleanSetAlgebra :=
  fun _ _ hA hB ↦ ⟨B.sup_mem hA hB, B.inf_mem hA hB⟩

/-- Upgrade a concrete Boolean set-algebra `(P, L)` to a Mathlib `BooleanSubalgebra (Set P)`. -/
def toBooleanSubalgebra (h : L.IsBooleanSetAlgebra) : _root_.BooleanSubalgebra (Set P) :=
  ⟨⟨L, fun _ hA _ hB ↦ (h hA hB).1, fun _ hA _ hB ↦ (h hA hB).2⟩, fun hA ↦ L.compl_mem hA,
    L.empty_mem⟩

/-- Membership in `ConcreteLogic.toBooleanSubalgebra`. -/
@[simp, grind =] theorem mem_toBooleanSubalgebra (h : L.IsBooleanSetAlgebra) {A : Set P} :
    A ∈ L.toBooleanSubalgebra h ↔ A ∈ L := Iff.rfl

/-- Order isomorphism between concrete Boolean set-algebras and `BooleanSubalgebra (Set P)`. -/
def booleanSetAlgebraOrderIso :
    {L : ConcreteLogic P // L.IsBooleanSetAlgebra} ≃o _root_.BooleanSubalgebra (Set P) where
  toFun L := L.1.toBooleanSubalgebra L.2
  invFun B := ⟨BooleanSubalgebra.toConcreteLogic B, isBooleanSetAlgebra_toConcreteLogic B⟩
  left_inv _ := Subtype.ext <| by ext; rfl
  right_inv _ := _root_.BooleanSubalgebra.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `ConcreteLogic.booleanSetAlgebraOrderIso`. -/
@[simp, grind =] theorem booleanSetAlgebraOrderIso_apply
    (S : {L : ConcreteLogic P // L.IsBooleanSetAlgebra}) :
    booleanSetAlgebraOrderIso S = S.1.toBooleanSubalgebra S.2 := by rfl

/-- Inverse evaluation of `ConcreteLogic.booleanSetAlgebraOrderIso`. -/
@[simp, grind =] theorem booleanSetAlgebraOrderIso_symm_apply
    (B : _root_.BooleanSubalgebra (Set P)) :
    (booleanSetAlgebraOrderIso.symm B).1 = BooleanSubalgebra.toConcreteLogic B := by rfl

/-- Every concrete Boolean set-algebra is lattice-ordered, with suprema `∪` and infima `∩`. -/
theorem IsBooleanSetAlgebra.isLatticeOrdered (h : L.IsBooleanSetAlgebra) :
    L.IsLatticeOrdered := fun A B ↦
  ⟨⟨⟨(A : Set P) ∪ B, (h A.2 B.2).1⟩,
    ⟨by rintro X (rfl | rfl); exacts [Set.subset_union_left, Set.subset_union_right],
      fun _ hC ↦ Set.union_subset (hC (Set.mem_insert A {B})) (hC (Set.mem_insert_of_mem A rfl))⟩⟩,
   ⟨⟨(A : Set P) ∩ B, (h A.2 B.2).2⟩,
    ⟨by rintro X (rfl | rfl); exacts [Set.inter_subset_left, Set.inter_subset_right],
      fun _ hD ↦ Set.subset_inter (hD (Set.mem_insert A {B})) (hD (Set.mem_insert_of_mem A rfl))⟩⟩⟩

/-- Every concrete Boolean set-algebra is closed under symmetric difference `symmDiff`. -/
theorem IsBooleanSetAlgebra.isSymmDiffClosed (h : L.IsBooleanSetAlgebra) :
    L.IsSymmDiffClosed := fun A B hA hB ↦ by
  rw [Set.symmDiff_def, Set.sdiff_eq, Set.sdiff_eq]
  exact (h (h hA (L.compl_mem hB)).2 (h hB (L.compl_mem hA)).2).1

/-- Canonical `BooleanAlgebra L` structure on a concrete Boolean set-algebra `(P, L)`, with joins
given by `∪` and meets given by `∩`. -/
@[instance_reducible, expose]
def IsBooleanSetAlgebra.toBooleanAlgebra (h : L.IsBooleanSetAlgebra) : BooleanAlgebra L where
  __ := (inferInstance : BoundedOrder L)
  sup A B := ⟨(A : Set P) ∪ B, (h A.2 B.2).1⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf A B := ⟨(A : Set P) ∩ B, (h A.2 B.2).2⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf A B C := (Set.union_inter_distrib_left (A : Set P) B C).ge
  compl := Compl.compl
  sdiff A B := ⟨(A : Set P) \ B, Set.sdiff_eq (A : Set P) B ▸ (h A.2 (L.compl_mem B.2)).2⟩
  himp A B := ⟨(B : Set P) ∪ (A : Set P)ᶜ, (h B.2 (L.compl_mem A.2)).1⟩
  sdiff_eq _ _ := Subtype.ext (Set.sdiff_eq _ _)
  himp_eq _ _ := rfl
  inf_compl_le_bot A := (Set.inter_compl_self (A : Set P)).le
  top_le_sup_compl A := (Set.union_compl_self (A : Set P)).ge

/-- Binary join in `IsBooleanSetAlgebra.toBooleanAlgebra` is set-theoretic union. -/
@[simp, grind =] theorem IsBooleanSetAlgebra.toBooleanAlgebra_sup (h : L.IsBooleanSetAlgebra)
    (A B : L) : @Max.max L h.toBooleanAlgebra.toMax A B = ⟨(A : Set P) ∪ B, (h A.2 B.2).1⟩ := rfl

/-- Binary meet in `IsBooleanSetAlgebra.toBooleanAlgebra` is set-theoretic intersection. -/
@[simp, grind =] theorem IsBooleanSetAlgebra.toBooleanAlgebra_inf (h : L.IsBooleanSetAlgebra)
    (A B : L) : @Min.min L h.toBooleanAlgebra.toMin A B = ⟨(A : Set P) ∩ B, (h A.2 B.2).2⟩ := rfl

/-- If `(L, ⊆)` carries a compatible `DistribLattice` structure, then `L.IsBooleanSetAlgebra`. -/
theorem isBooleanSetAlgebra_of_distribLattice (inst : DistribLattice L)
    (hpo : inst.toPartialOrder = (inferInstance : PartialOrder L)) : L.IsBooleanSetAlgebra := by
  rw [isBooleanSetAlgebra_iff_union_mem]
  intro A_set B_set hA hB
  let A : L := ⟨A_set, hA⟩
  let B : L := ⟨B_set, hB⟩
  let supFn : L → L → L := @Max.max L inst.toMax
  let infFn : L → L → L := @Min.min L inst.toMin
  have hle_eq : inst.toLE = (inferInstance : LE L) :=
    congrArg (fun po : PartialOrder L ↦ po.toLE) hpo
  have hle : ∀ {X Y : L}, @LE.le L inst.toLE X Y ↔ X ≤ Y := by intro X Y; rw [hle_eq]
  have hsup_lub (X Y : L) : IsLUB {X, Y} (supFn X Y) := by
    have h := @isLUB_pair L inst.toSemilatticeSup X Y; rwa [hle_eq] at h
  have hinf_glb (X Y : L) : IsGLB {X, Y} (infFn X Y) := by
    have h := @isGLB_pair L inst.toSemilatticeInf X Y; rwa [hle_eq] at h
  let C : L := infFn A Bᶜ
  have hCA : C ≤ A := (hinf_glb A Bᶜ).1 (Set.mem_insert A {Bᶜ})
  have hCB_orth : Orthoposet.Orthogonal C B :=
    (Orthoposet.orthogonal_iff C B).mpr ((hinf_glb A Bᶜ).1 (Set.mem_insert_of_mem A rfl))
  have hsup_CB : supFn C B = OrthomodularPoset.orthJoin hCB_orth :=
    OrthomodularPoset.eq_orthJoin_of_isLUB hCB_orth (hsup_lub C B)
  have hsup_BcB : supFn Bᶜ B = ⊤ := (hsup_lub Bᶜ B).unique (Orthoposet.isLUB_compl_left B)
  have hdistrib : supFn C B = supFn A B := by
    have hd : supFn (infFn A Bᶜ) B = infFn (supFn A B) (supFn Bᶜ B) :=
      @sup_inf_right L inst A Bᶜ B
    change supFn (infFn A Bᶜ) B = supFn A B
    rw [hd, hsup_BcB]
    exact @inf_of_le_left L inst.toSemilatticeInf (supFn A B) ⊤ (hle.mpr le_top)
  have hcoe_eq : ((supFn A B : L) : Set P) = (C : Set P) ∪ B := by
    rw [← hdistrib, hsup_CB, coe_orthJoin]
  exact Set.Subset.antisymm (union_subset_of_isLUB (hsup_lub A B))
    (hcoe_eq ▸ Set.union_subset_union_left B_set hCA) ▸ (supFn A B).2

/-- Distributivity criterion: `(L, ⊆)` carries a compatible `DistribLattice` structure iff
`(P, L)` is a concrete Boolean set-algebra. -/
theorem exists_distribLattice_iff_isBooleanSetAlgebra :
    (∃ inst : DistribLattice L, inst.toPartialOrder = (inferInstance : PartialOrder L)) ↔
      L.IsBooleanSetAlgebra :=
  ⟨fun ⟨inst, hpo⟩ ↦ isBooleanSetAlgebra_of_distribLattice inst hpo,
    fun h ↦ ⟨h.toBooleanAlgebra.toDistribLattice, rfl⟩⟩

/-- Boolean criterion: `(L, ⊆)` carries a compatible `BooleanAlgebra` structure iff `(P, L)` is a
concrete Boolean set-algebra. -/
theorem exists_booleanAlgebra_iff_isBooleanSetAlgebra :
    (∃ inst : BooleanAlgebra L, inst.toPartialOrder = (inferInstance : PartialOrder L)) ↔
      L.IsBooleanSetAlgebra :=
  ⟨fun ⟨inst, hpo⟩ ↦ isBooleanSetAlgebra_of_distribLattice inst.toDistribLattice hpo,
    fun h ↦ ⟨h.toBooleanAlgebra, rfl⟩⟩

end BooleanSetAlgebra

end ConcreteLogic

end PaperLib
