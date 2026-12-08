/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.CanonicalHypergroup.Defs
public import PaperLib.Algebra.Hyperstructure.HvGroup

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# $H_v$-Subgroups, Closed $H_v$-Subgroups, Commutative $H_v$-Groups, and Separation Witnesses

This module complements `PaperLib.Algebra.Hyperstructure.HvGroup` and
`PaperLib.Algebra.Group.CanonicalHypergroup.Defs` with the theory of $H_v$-subgroups (internal
reproduction `a ∘ K = K = K ∘ a`), closed $H_v$-subgroups (additionally closed under two-sided
hyperdivision `a \ b ⊆ K` and `b / a ⊆ K`), commutative $H_v$-groups, restricted hyperoperations,
multiplicative $H_v$-group typeclasses, and finite separation witnesses. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Hyperop.IsSemihypergroup`: predicate for a total, associative binary hyperoperation.
- `Hyperop.IsCommHvGroup`: predicate for a commutative $H_v$-group hyperoperation.
- `Hyperop.IsHvSubgroup`: predicate for an $H_v$-subgroup (nonempty subset `K` satisfying internal
  two-sided reproduction `a ∘ K = K = K ∘ a` for all `a ∈ K`, matching `Hyperop.IsSubhypergroup`).
- `Hyperop.restrictHop`: restricted binary hyperoperation on a subtype `↥K`.
- `Hyperop.IsClosedHvSubgroup`: predicate for a closed $H_v$-subgroup (an $H_v$-subgroup closed
  under left and right hyperdivision `b ∈ a ∘ x → x ∈ K` and `b ∈ x ∘ a → x ∈ K`).
- `Hyperop.HvGroup`, `Hyperop.CommHvGroup`: multiplicative $H_v$-group and commutative $H_v$-group
  typeclasses extending `Hypergroupoid`, with `Hyperop.HvGroup.toAddHvGroup`.
- `Hyperop.HvSubgroup`: `SetLike` structure of bundled $H_v$-subgroups with
  `Hyperop.HvSubgroup.ofIsHvSubgroup`, `Hyperop.HvSubgroup.toAddHvSubgroup`,
  `Hyperop.HvSubgroup.toHvGroup`, and `Hyperop.HvSubgroup.instHvGroup`.
- `Hyperop.ClosedHvSubgroup`: `SetLike` structure of bundled closed $H_v$-subgroups extending
  `Hyperop.HvSubgroup`, with binary intersection `Hyperop.ClosedHvSubgroup.inter`.

## Main results

- `Hyperop.IsMartyHypergroup.isSemihypergroup`, `Hyperop.IsWeakAssoc.hopSet_inter_nonempty`:
  semihypergroup inclusion for Marty hypergroups and setwise weak associativity.
- `Hyperop.isHvSubgroup_iff_isSubhypergroup`, `Hyperop.IsHvSubgroup.hop_subset`,
  `Hyperop.IsHvSubgroup.hopSet_self`, `Hyperop.IsHvSubgroup.hopSet_subset`,
  `Hyperop.isHvSubgroup_univ`, `Hyperop.IsHvSubgroup.image_of_isGoodHom`:
  closure, idempotence, and good-homomorphism direct-image calculus for $H_v$-subgroups.
- `Hyperop.IsHvSubgroup.isTotal_restrict`, `Hyperop.IsHvSubgroup.isWeakAssoc_restrict`,
  `Hyperop.IsComm.restrictHop`, `Hyperop.IsHvSubgroup.isHvGroup_restrict`: restricted
  hyperoperation inheritance and induced $H_v$-group structure on every $H_v$-subgroup.
- `Hyperop.isClosedHvSubgroup_iff_disjoint`, `Hyperop.isClosedHvSubgroup_iff_of_isReproductive`,
  `Hyperop.isClosedHvSubgroup_univ`, `Hyperop.IsClosedHvSubgroup.inter`,
  `Hyperop.IsClosedHvSubgroup.preimage_of_isGoodHom`: characterizations, intersection closure, and
  good-homomorphism preimage closure for closed $H_v$-subgroups.
- `Hyperop.instHvGroupOfMartyHypergroup`: canonical `HvGroup` instance on every `MartyHypergroup`.
- `Hyperop.exists_isHvGroup_not_isAssoc`, `Hyperop.exists_isHvGroup_not_isComm`,
  `Hyperop.exists_subsemihypergroup_not_isHvSubgroup`,
  `Hyperop.exists_isHvSubgroup_not_isClosedHvSubgroup`,
  `Hyperop.exists_isHvSubgroup_inter_not_isHvSubgroup`: strict finite separation witnesses.

## References

- Thomas Vougiouklis, *$H_v$-groups defined on the same set*, Discrete Mathematics 155 (1996),
  no. 1–3, 259–265, doi:10.1016/0012-365x(94)00390-5.
- Piergiulio Corsini and Violeta Leoreanu, *Applications of Hyperstructure Theory*, Advances in
  Mathematics, vol. 5, Springer, 2003, doi:10.1007/978-1-4757-3714-1.
- Bijan Davvaz, *Polygroup Theory and Related Systems*, World Scientific, 2012,
  doi:10.1142/8593.

## Tags

hyperstructure, Hv-group, Hv-subgroup, closed Hv-subgroup, hyperdivision, weak associativity
-/

public section

namespace Hyperop

section PredicatesAndSubgroups
variable {H H' : Type*}

/-- A semihypergroup hyperoperation is a total, associative binary hyperoperation. -/
@[expose] def IsSemihypergroup (hop : H → H → Set H) : Prop := IsTotal hop ∧ IsAssoc hop

/-- Definitional unfolding of `Hyperop.IsSemihypergroup`. -/
lemma isSemihypergroup_def (hop : H → H → Set H) :
    IsSemihypergroup hop = (IsTotal hop ∧ IsAssoc hop) := rfl

/-- Characterization of `Hyperop.IsSemihypergroup`. -/
@[grind =] lemma isSemihypergroup_iff {hop : H → H → Set H} :
    IsSemihypergroup hop ↔ IsTotal hop ∧ IsAssoc hop := Iff.rfl

/-- Every Marty hypergroup hyperoperation is a semihypergroup hyperoperation. -/
theorem IsMartyHypergroup.isSemihypergroup {hop : H → H → Set H} (h : IsMartyHypergroup hop) :
    IsSemihypergroup hop := ⟨h.1, h.2.1⟩

/-- Weak associativity lifts to nonempty subsets `A, B, C : Set H`:
`A ∘ (B ∘ C) ∩ (A ∘ B) ∘ C` is nonempty. -/
theorem IsWeakAssoc.hopSet_inter_nonempty {hop : H → H → Set H} (hw : IsWeakAssoc hop)
    {A B C : Set H} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    (hopSet hop A (hopSet hop B C) ∩ hopSet hop (hopSet hop A B) C).Nonempty := by
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  rcases hC with ⟨c, hc⟩
  obtain ⟨z, hzL, hzR⟩ := hw a b c
  rcases mem_hopLeft_iff.mp hzL with ⟨v, hv, hzv⟩
  rcases mem_hopRight_iff.mp hzR with ⟨u, hu, hzu⟩
  refine ⟨z, mem_hopSet_iff.mpr ⟨a, ha, v, mem_hopSet_iff.mpr ⟨b, hb, c, hc, hv⟩, hzv⟩,
    mem_hopSet_iff.mpr ⟨u, mem_hopSet_iff.mpr ⟨a, ha, b, hb, hu⟩, c, hc, hzu⟩⟩

/-- A commutative (abelian) $H_v$-group hyperoperation is an $H_v$-group hyperoperation that is
also commutative. -/
@[expose] def IsCommHvGroup (hop : H → H → Set H) : Prop := IsHvGroup hop ∧ IsComm hop

/-- Definitional unfolding of `Hyperop.IsCommHvGroup`. -/
lemma isCommHvGroup_def (hop : H → H → Set H) :
    IsCommHvGroup hop = (IsHvGroup hop ∧ IsComm hop) := rfl

/-- Characterization of `Hyperop.IsCommHvGroup`. -/
@[grind =] lemma isCommHvGroup_iff {hop : H → H → Set H} :
    IsCommHvGroup hop ↔ IsHvGroup hop ∧ IsComm hop := Iff.rfl

/-- Extract `IsHvGroup` from `IsCommHvGroup`. -/
theorem IsCommHvGroup.isHvGroup {hop : H → H → Set H} (h : IsCommHvGroup hop) :
    IsHvGroup hop := h.1

/-- Extract `IsComm` from `IsCommHvGroup`. -/
theorem IsCommHvGroup.isComm {hop : H → H → Set H} (h : IsCommHvGroup hop) :
    IsComm hop := h.2

/-- An $H_v$-subgroup (subhypergroup) of `(H, hop)` is a nonempty subset `K ⊆ H` satisfying
internal two-sided reproduction `a ∘ K = K = K ∘ a` for all `a ∈ K`. -/
@[expose] def IsHvSubgroup (hop : H → H → Set H) (K : Set H) : Prop :=
  K.Nonempty ∧ ∀ a ∈ K, hopLeft hop a K = K ∧ hopRight hop K a = K

/-- Definitional unfolding of `Hyperop.IsHvSubgroup`. -/
lemma isHvSubgroup_def (hop : H → H → Set H) (K : Set H) :
    IsHvSubgroup hop K =
      (K.Nonempty ∧ ∀ a ∈ K, hopLeft hop a K = K ∧ hopRight hop K a = K) := rfl

/-- Characterization of `Hyperop.IsHvSubgroup`. -/
@[grind =] lemma isHvSubgroup_iff {hop : H → H → Set H} {K : Set H} :
    IsHvSubgroup hop K ↔
      K.Nonempty ∧ ∀ a ∈ K, hopLeft hop a K = K ∧ hopRight hop K a = K := Iff.rfl

/-- `Hyperop.IsHvSubgroup` coincides with `Hyperop.IsSubhypergroup`. -/
theorem isHvSubgroup_iff_isSubhypergroup {hop : H → H → Set H} {K : Set H} :
    IsHvSubgroup hop K ↔ IsSubhypergroup hop K := Iff.rfl

/-- An $H_v$-subgroup is nonempty. -/
theorem IsHvSubgroup.nonempty {hop : H → H → Set H} {K : Set H} (hK : IsHvSubgroup hop K) :
    K.Nonempty := hK.1

/-- Left reproduction `a ∘ K = K` inside an $H_v$-subgroup `K`. -/
theorem IsHvSubgroup.hopLeft_eq {hop : H → H → Set H} {K : Set H} (hK : IsHvSubgroup hop K)
    {a : H} (ha : a ∈ K) : hopLeft hop a K = K := (hK.2 a ha).1

/-- Right reproduction `K ∘ a = K` inside an $H_v$-subgroup `K`. -/
theorem IsHvSubgroup.hopRight_eq {hop : H → H → Set H} {K : Set H} (hK : IsHvSubgroup hop K)
    {a : H} (ha : a ∈ K) : hopRight hop K a = K := (hK.2 a ha).2

/-- Every $H_v$-subgroup satisfies `Hyperop.IsSubhypergroup`. -/
theorem IsHvSubgroup.isSubhypergroup {hop : H → H → Set H} {K : Set H}
    (hK : IsHvSubgroup hop K) : IsSubhypergroup hop K := hK

/-- Every `IsSubhypergroup hop K` is an $H_v$-subgroup. -/
theorem IsSubhypergroup.isHvSubgroup {hop : H → H → Set H} {K : Set H}
    (hK : IsSubhypergroup hop K) : IsHvSubgroup hop K := hK

/-- An $H_v$-subgroup is closed under `hop`: `hop a b ⊆ K` for all `a, b ∈ K`. -/
theorem IsHvSubgroup.hop_subset {hop : H → H → Set H} {K : Set H} (hK : IsHvSubgroup hop K)
    {a b : H} (ha : a ∈ K) (hb : b ∈ K) : hop a b ⊆ K :=
  hK.isSubhypergroup.hop_subset ha hb

/-- Every $H_v$-subgroup is setwise idempotent: `hopSet hop K K = K`. -/
theorem IsHvSubgroup.hopSet_self {hop : H → H → Set H} {K : Set H} (hK : IsHvSubgroup hop K) :
    hopSet hop K K = K := hK.isSubhypergroup.hopSet_self

/-- Setwise closure of an $H_v$-subgroup: `hopSet hop A B ⊆ K` whenever `A ⊆ K` and `B ⊆ K`. -/
theorem IsHvSubgroup.hopSet_subset {hop : H → H → Set H} {K : Set H} (hK : IsHvSubgroup hop K)
    {A B : Set H} (hA : A ⊆ K) (hB : B ⊆ K) : hopSet hop A B ⊆ K := fun _ hz ↦ by
  rcases mem_hopSet_iff.mp hz with ⟨a, ha, b, hb, hzab⟩
  exact hK.hop_subset (hA ha) (hB hb) hzab

/-- For any reproductive hyperoperation on a nonempty carrier `H`, `Set.univ` is an
$H_v$-subgroup. -/
theorem isHvSubgroup_univ {hop : H → H → Set H} [Nonempty H] (hr : IsReproductive hop) :
    IsHvSubgroup hop Set.univ := hr.isSubhypergroup_univ

/-- Direct image of an $H_v$-subgroup under a good homomorphism is an $H_v$-subgroup. -/
theorem IsHvSubgroup.image_of_isGoodHom {hop : H → H → Set H} {hop' : H' → H' → Set H'}
    {f : H → H'} (hf : IsGoodHom hop hop' f) {K : Set H} (hK : IsHvSubgroup hop K) :
    IsHvSubgroup hop' (f '' K) := by
  refine ⟨hK.1.image f, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨?_, ?_⟩
  · ext y
    simp only [mem_hopLeft_iff, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hy⟩
      rw [← hf a b] at hy
      rcases hy with ⟨z, hz, rfl⟩
      exact ⟨z, hK.hop_subset ha hb hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ hopLeft hop a K := (hK.hopLeft_eq ha).symm ▸ hz
      rcases mem_hopLeft_iff.mp hz' with ⟨b, hb, hzab⟩
      exact ⟨f b, ⟨b, hb, rfl⟩, hf a b ▸ ⟨z, hzab, rfl⟩⟩
  · ext y
    simp only [mem_hopRight_iff, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hy⟩
      rw [← hf b a] at hy
      rcases hy with ⟨z, hz, rfl⟩
      exact ⟨z, hK.hop_subset hb ha hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ hopRight hop K a := (hK.hopRight_eq ha).symm ▸ hz
      rcases mem_hopRight_iff.mp hz' with ⟨b, hb, hzab⟩
      exact ⟨f b, ⟨b, hb, rfl⟩, hf b a ▸ ⟨z, hzab, rfl⟩⟩

/-- Restricted binary hyperoperation on a subtype `↥K`. -/
@[expose] def restrictHop (hop : H → H → Set H) (K : Set H) (x y : K) : Set K :=
  {z : K | (z : H) ∈ hop x.1 y.1}

/-- Definitional unfolding of `Hyperop.restrictHop`. -/
lemma restrictHop_def (hop : H → H → Set H) (K : Set H) (x y : K) :
    restrictHop hop K x y = {z : K | (z : H) ∈ hop x.1 y.1} := rfl

/-- Membership characterization for `Hyperop.restrictHop`. -/
@[simp, grind =] lemma mem_restrictHop_iff {hop : H → H → Set H} {K : Set H} {x y z : K} :
    z ∈ restrictHop hop K x y ↔ (z : H) ∈ hop x.1 y.1 := Iff.rfl

/-- If `hop` is total and `K` is an $H_v$-subgroup, then `restrictHop hop K` is total. -/
theorem IsHvSubgroup.isTotal_restrict {hop : H → H → Set H} (htot : IsTotal hop)
    {K : Set H} (hK : IsHvSubgroup hop K) : IsTotal (restrictHop hop K) := fun x y ↦ by
  obtain ⟨z, hz⟩ := htot x.1 y.1
  exact ⟨⟨z, hK.hop_subset x.2 y.2 hz⟩, hz⟩

/-- If `hop` is weakly associative and `K` is an $H_v$-subgroup, then `restrictHop hop K`
is weakly associative on `↥K`. -/
theorem IsHvSubgroup.isWeakAssoc_restrict {hop : H → H → Set H} (hw : IsWeakAssoc hop)
    {K : Set H} (hK : IsHvSubgroup hop K) : IsWeakAssoc (restrictHop hop K) := fun a b c ↦ by
  obtain ⟨z, hzL, hzR⟩ := hw a.1 b.1 c.1
  rcases mem_hopLeft_iff.mp hzL with ⟨v, hv, hzv⟩
  rcases mem_hopRight_iff.mp hzR with ⟨u, hu, hzu⟩
  have hvK : v ∈ K := hK.hop_subset b.2 c.2 hv
  have hzK : z ∈ K := hK.hop_subset a.2 hvK hzv
  have huK : u ∈ K := hK.hop_subset a.2 b.2 hu
  exact ⟨⟨z, hzK⟩, mem_hopLeft_iff.mpr ⟨⟨v, hvK⟩, hv, hzv⟩,
    mem_hopRight_iff.mpr ⟨⟨u, huK⟩, hu, hzu⟩⟩

/-- If `hop` is commutative and `K` is a subset, then `restrictHop hop K` is commutative. -/
theorem IsComm.restrictHop {hop : H → H → Set H} (hc : IsComm hop) (K : Set H) :
    IsComm (restrictHop hop K) := fun x y ↦ by
  ext z
  simp only [mem_restrictHop_iff]
  rw [hc x.1 y.1]

/-- Every $H_v$-subgroup `K` of an $H_v$-group forms an $H_v$-group on `↥K` under the restricted
hyperoperation `restrictHop hop K`. -/
theorem IsHvSubgroup.isHvGroup_restrict {hop : H → H → Set H}
    (htot : IsTotal hop) (hw : IsWeakAssoc hop) {K : Set H}
    (hK : IsHvSubgroup hop K) : IsHvGroup (restrictHop hop K) := by
  refine ⟨hK.isTotal_restrict htot, hK.isWeakAssoc_restrict hw, fun a ↦ ⟨?_, ?_⟩⟩
  · ext b
    simp only [mem_hopLeft_iff, Set.mem_univ, iff_true, mem_restrictHop_iff]
    have hb : b.1 ∈ hopLeft hop a.1 K := (hK.hopLeft_eq a.2).symm ▸ b.2
    rcases mem_hopLeft_iff.mp hb with ⟨u, hu, hbu⟩
    exact ⟨⟨u, hu⟩, trivial, hbu⟩
  · ext b
    simp only [mem_hopRight_iff, Set.mem_univ, iff_true, mem_restrictHop_iff]
    have hb : b.1 ∈ hopRight hop K a.1 := (hK.hopRight_eq a.2).symm ▸ b.2
    rcases mem_hopRight_iff.mp hb with ⟨v, hv, hbv⟩
    exact ⟨⟨v, hv⟩, trivial, hbv⟩

/-- Synonym for `Hyperop.IsHvSubgroup`: every $H_v$-subgroup satisfies internal two-sided
reproduction `a ∘ K = K = K ∘ a`. -/
@[expose] def IsReproductiveHvSubgroup (hop : H → H → Set H) (K : Set H) : Prop :=
  IsHvSubgroup hop K

/-- Definitional unfolding of `Hyperop.IsReproductiveHvSubgroup`. -/
lemma isReproductiveHvSubgroup_def (hop : H → H → Set H) (K : Set H) :
    IsReproductiveHvSubgroup hop K = IsHvSubgroup hop K := rfl

/-- Characterization of `Hyperop.IsReproductiveHvSubgroup`. -/
@[grind =] lemma isReproductiveHvSubgroup_iff {hop : H → H → Set H} {K : Set H} :
    IsReproductiveHvSubgroup hop K ↔ IsHvSubgroup hop K := Iff.rfl

/-- Every reproductive $H_v$-subgroup satisfies `Hyperop.IsSubhypergroup`. -/
theorem IsReproductiveHvSubgroup.isSubhypergroup {hop : H → H → Set H} {K : Set H}
    (hK : IsReproductiveHvSubgroup hop K) : IsSubhypergroup hop K := hK

/-- Equivalence between `IsReproductiveHvSubgroup` and `IsSubhypergroup`. -/
theorem isReproductiveHvSubgroup_iff_isSubhypergroup {hop : H → H → Set H} {K : Set H} :
    IsReproductiveHvSubgroup hop K ↔ IsSubhypergroup hop K := Iff.rfl

/-- Every reproductive $H_v$-subgroup `K` of an $H_v$-group forms an $H_v$-group on `↥K`
under the restricted hyperoperation `restrictHop hop K`. -/
theorem IsReproductiveHvSubgroup.isHvGroup_restrict {hop : H → H → Set H}
    (htot : IsTotal hop) (hw : IsWeakAssoc hop) {K : Set H}
    (hK : IsReproductiveHvSubgroup hop K) : IsHvGroup (restrictHop hop K) :=
  IsHvSubgroup.isHvGroup_restrict htot hw hK

/-- A closed $H_v$-subgroup of `(H, hop)` is an $H_v$-subgroup `K` that is also closed under
two-sided hyperdivision: for all `a, b ∈ K` and `x : H`, `b ∈ hop a x → x ∈ K` (right closedness,
`a \ b ⊆ K`) and `b ∈ hop x a → x ∈ K` (left closedness, `b / a ⊆ K`). -/
@[expose] def IsClosedHvSubgroup (hop : H → H → Set H) (K : Set H) : Prop :=
  IsHvSubgroup hop K ∧
    ∀ a ∈ K, ∀ b ∈ K, ∀ x : H, (b ∈ hop a x → x ∈ K) ∧ (b ∈ hop x a → x ∈ K)

/-- Definitional unfolding of `Hyperop.IsClosedHvSubgroup`. -/
lemma isClosedHvSubgroup_def (hop : H → H → Set H) (K : Set H) :
    IsClosedHvSubgroup hop K =
      (IsHvSubgroup hop K ∧
        ∀ a ∈ K, ∀ b ∈ K, ∀ x : H, (b ∈ hop a x → x ∈ K) ∧ (b ∈ hop x a → x ∈ K)) := rfl

/-- Characterization of `Hyperop.IsClosedHvSubgroup`. -/
@[grind =] lemma isClosedHvSubgroup_iff {hop : H → H → Set H} {K : Set H} :
    IsClosedHvSubgroup hop K ↔
      IsHvSubgroup hop K ∧
        ∀ a ∈ K, ∀ b ∈ K, ∀ x : H, (b ∈ hop a x → x ∈ K) ∧ (b ∈ hop x a → x ∈ K) := Iff.rfl

/-- Every closed $H_v$-subgroup is an $H_v$-subgroup. -/
theorem IsClosedHvSubgroup.isHvSubgroup {hop : H → H → Set H} {K : Set H}
    (hK : IsClosedHvSubgroup hop K) : IsHvSubgroup hop K := hK.1

/-- Every closed $H_v$-subgroup is nonempty. -/
theorem IsClosedHvSubgroup.nonempty {hop : H → H → Set H} {K : Set H}
    (hK : IsClosedHvSubgroup hop K) : K.Nonempty := hK.1.nonempty

/-- Every closed $H_v$-subgroup is closed under `hop`. -/
theorem IsClosedHvSubgroup.hop_subset {hop : H → H → Set H} {K : Set H}
    (hK : IsClosedHvSubgroup hop K) {a b : H} (ha : a ∈ K) (hb : b ∈ K) : hop a b ⊆ K :=
  hK.1.hop_subset ha hb

/-- Right closedness (closure under left hyperdivision `a \ b ⊆ K`):
if `a, b ∈ K` and `b ∈ hop a x`, then `x ∈ K`. -/
theorem IsClosedHvSubgroup.mem_of_mem_hop_left {hop : H → H → Set H} {K : Set H}
    (hK : IsClosedHvSubgroup hop K) {a b x : H} (ha : a ∈ K) (hb : b ∈ K)
    (h : b ∈ hop a x) : x ∈ K := (hK.2 a ha b hb x).1 h

/-- Left closedness (closure under right hyperdivision `b / a ⊆ K`):
if `a, b ∈ K` and `b ∈ hop x a`, then `x ∈ K`. -/
theorem IsClosedHvSubgroup.mem_of_mem_hop_right {hop : H → H → Set H} {K : Set H}
    (hK : IsClosedHvSubgroup hop K) {a b x : H} (ha : a ∈ K) (hb : b ∈ K)
    (h : b ∈ hop x a) : x ∈ K := (hK.2 a ha b hb x).2 h

/-- Set-intersection characterization of closed $H_v$-subgroups (Corsini–Leoreanu): an
$H_v$-subgroup `K` is closed iff `(K ∘ x) ∩ K ≠ ∅ → x ∈ K` and `(x ∘ K) ∩ K ≠ ∅ → x ∈ K` for
every `x : H`. -/
theorem isClosedHvSubgroup_iff_disjoint {hop : H → H → Set H} {K : Set H} :
    IsClosedHvSubgroup hop K ↔
      IsHvSubgroup hop K ∧
        ∀ x : H, ((hopRight hop K x ∩ K).Nonempty → x ∈ K) ∧
          ((hopLeft hop x K ∩ K).Nonempty → x ∈ K) := by
  refine ⟨fun hK ↦ ⟨hK.1, fun x ↦ ⟨?_, ?_⟩⟩, fun ⟨hsub, hdisj⟩ ↦ ⟨hsub, fun a ha b hb x ↦ ⟨?_, ?_⟩⟩⟩
  · rintro ⟨b, hbR, hbK⟩
    rcases mem_hopRight_iff.mp hbR with ⟨a, haK, hbax⟩
    exact hK.mem_of_mem_hop_left haK hbK hbax
  · rintro ⟨b, hbL, hbK⟩
    rcases mem_hopLeft_iff.mp hbL with ⟨a, haK, hbxa⟩
    exact hK.mem_of_mem_hop_right haK hbK hbxa
  · intro hbax
    exact (hdisj x).1 ⟨b, mem_hopRight_iff.mpr ⟨a, ha, hbax⟩, hb⟩
  · intro hbxa
    exact (hdisj x).2 ⟨b, mem_hopLeft_iff.mpr ⟨a, ha, hbxa⟩, hb⟩

/-- Fundamental characterization of closed $H_v$-subgroups in a reproductive hypergroupoid (in
particular any $H_v$-group): `K` is a closed $H_v$-subgroup iff `K` is nonempty, closed under
`hop`, and closed under two-sided hyperdivision; internal reproduction `a ∘ K = K = K ∘ a` follows
automatically from ambient reproduction and hyperdivision closure. -/
theorem isClosedHvSubgroup_iff_of_isReproductive {hop : H → H → Set H}
    (hr : IsReproductive hop) {K : Set H} :
    IsClosedHvSubgroup hop K ↔
      K.Nonempty ∧ (∀ a ∈ K, ∀ b ∈ K, hop a b ⊆ K) ∧
        ∀ a ∈ K, ∀ b ∈ K, ∀ x : H, (b ∈ hop a x → x ∈ K) ∧ (b ∈ hop x a → x ∈ K) := by
  refine ⟨fun hK ↦ ⟨hK.nonempty, fun _ ha _ hb ↦ hK.hop_subset ha hb, hK.2⟩,
    fun ⟨hne, hcl, hdiv⟩ ↦ ⟨⟨hne, fun a ha ↦ ⟨?_, ?_⟩⟩, hdiv⟩⟩
  · ext b
    constructor
    · intro hb
      rcases mem_hopLeft_iff.mp hb with ⟨u, hu, hbu⟩
      exact hcl a ha u hu hbu
    · intro hb
      have hbu : b ∈ hopLeft hop a Set.univ := (hr a).1.symm ▸ Set.mem_univ b
      rcases mem_hopLeft_iff.mp hbu with ⟨x, _, hbx⟩
      exact mem_hopLeft_iff.mpr ⟨x, (hdiv a ha b hb x).1 hbx, hbx⟩
  · ext b
    constructor
    · intro hb
      rcases mem_hopRight_iff.mp hb with ⟨u, hu, hbu⟩
      exact hcl u hu a ha hbu
    · intro hb
      have hbu : b ∈ hopRight hop Set.univ a := (hr a).2.symm ▸ Set.mem_univ b
      rcases mem_hopRight_iff.mp hbu with ⟨x, _, hbx⟩
      exact mem_hopRight_iff.mpr ⟨x, (hdiv a ha b hb x).2 hbx, hbx⟩

/-- The whole carrier `Set.univ` is a closed $H_v$-subgroup whenever `H` is nonempty and `hop` is
reproductive. -/
theorem isClosedHvSubgroup_univ {hop : H → H → Set H} [Nonempty H] (hr : IsReproductive hop) :
    IsClosedHvSubgroup hop Set.univ :=
  ⟨isHvSubgroup_univ hr, fun _ _ _ _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩⟩

/-- Binary intersection of two closed $H_v$-subgroups is a closed $H_v$-subgroup whenever
nonempty (unlike general $H_v$-subgroups, whose nonempty intersection may fail reproduction). -/
theorem IsClosedHvSubgroup.inter {hop : H → H → Set H} {K₁ K₂ : Set H}
    (h₁ : IsClosedHvSubgroup hop K₁) (h₂ : IsClosedHvSubgroup hop K₂)
    (hne : (K₁ ∩ K₂).Nonempty) :
    IsClosedHvSubgroup hop (K₁ ∩ K₂) := by
  refine ⟨⟨hne, fun a ha ↦ ⟨?_, ?_⟩⟩,
    fun a ha b hb x ↦ ⟨fun h ↦ ⟨h₁.mem_of_mem_hop_left ha.1 hb.1 h,
      h₂.mem_of_mem_hop_left ha.2 hb.2 h⟩,
      fun h ↦ ⟨h₁.mem_of_mem_hop_right ha.1 hb.1 h,
      h₂.mem_of_mem_hop_right ha.2 hb.2 h⟩⟩⟩
  · ext b
    constructor
    · intro hb
      rcases mem_hopLeft_iff.mp hb with ⟨u, hu, hbu⟩
      exact ⟨h₁.hop_subset ha.1 hu.1 hbu, h₂.hop_subset ha.2 hu.2 hbu⟩
    · intro hb
      have hb₁ : b ∈ hopLeft hop a K₁ := (h₁.isHvSubgroup.hopLeft_eq ha.1).symm ▸ hb.1
      rcases mem_hopLeft_iff.mp hb₁ with ⟨x, hx₁, hbx⟩
      exact mem_hopLeft_iff.mpr ⟨x, ⟨hx₁, h₂.mem_of_mem_hop_left ha.2 hb.2 hbx⟩, hbx⟩
  · ext b
    constructor
    · intro hb
      rcases mem_hopRight_iff.mp hb with ⟨u, hu, hbu⟩
      exact ⟨h₁.hop_subset hu.1 ha.1 hbu, h₂.hop_subset hu.2 ha.2 hbu⟩
    · intro hb
      have hb₁ : b ∈ hopRight hop K₁ a := (h₁.isHvSubgroup.hopRight_eq ha.1).symm ▸ hb.1
      rcases mem_hopRight_iff.mp hb₁ with ⟨x, hx₁, hbx⟩
      exact mem_hopRight_iff.mpr ⟨x, ⟨hx₁, h₂.mem_of_mem_hop_right ha.2 hb.2 hbx⟩, hbx⟩

/-- Preimage of a closed $H_v$-subgroup under a good homomorphism from a reproductive
hypergroupoid is a closed $H_v$-subgroup whenever nonempty. -/
theorem IsClosedHvSubgroup.preimage_of_isGoodHom {hop : H → H → Set H} {hop' : H' → H' → Set H'}
    (hr : IsReproductive hop) {f : H → H'} (hf : IsGoodHom hop hop' f) {K' : Set H'}
    (hK' : IsClosedHvSubgroup hop' K') (hne : (f ⁻¹' K').Nonempty) :
    IsClosedHvSubgroup hop (f ⁻¹' K') := by
  rw [isClosedHvSubgroup_iff_of_isReproductive hr]
  refine ⟨hne, fun a ha b hb z hz ↦ ?_, fun a ha b hb x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · change f z ∈ K'
    exact hK'.hop_subset ha hb (hf a b ▸ ⟨z, hz, rfl⟩)
  · change f x ∈ K'
    exact hK'.mem_of_mem_hop_left ha hb (hf a x ▸ ⟨b, h, rfl⟩)
  · change f x ∈ K'
    exact hK'.mem_of_mem_hop_right ha hb (hf x a ▸ ⟨b, h, rfl⟩)

/-- Every closed $H_v$-subgroup `K` of an $H_v$-group forms an $H_v$-group on `↥K` under
`restrictHop hop K`. -/
theorem IsClosedHvSubgroup.isHvGroup_restrict {hop : H → H → Set H}
    (htot : IsTotal hop) (hw : IsWeakAssoc hop) {K : Set H}
    (hK : IsClosedHvSubgroup hop K) : IsHvGroup (restrictHop hop K) :=
  hK.isHvSubgroup.isHvGroup_restrict htot hw

end PredicatesAndSubgroups

/-! ### Section 2: Bundled `HvGroup`, `CommHvGroup`, `HvSubgroup`, and `ClosedHvSubgroup` -/

/-- A Vougiouklis $H_v$-group extending `Hypergroupoid`: a carrier `H` with a nonempty, weakly
associative, two-sided reproductive binary hyperoperation `Hypergroupoid.hop`. -/
class HvGroup (H : Type*) extends Hypergroupoid H where
  /-- Weak associativity `a ∘ (b ∘ c) ∩ (a ∘ b) ∘ c ≠ ∅` for all `a, b, c : H`. -/
  hop_weak_assoc : ∀ a b c : H,
    (hopLeft hop a (hop b c) ∩ hopRight hop (hop a b) c).Nonempty
  /-- Left reproductivity `a ∘ H = H`. -/
  reprod_left : ∀ a : H, hopLeft hop a Set.univ = Set.univ
  /-- Right reproductivity `H ∘ a = H`. -/
  reprod_right : ∀ a : H, hopRight hop Set.univ a = Set.univ

/-- A commutative (abelian) $H_v$-group extending `HvGroup`: an $H_v$-group whose hyperoperation
satisfies `x ∘ y = y ∘ x`. -/
class CommHvGroup (H : Type*) extends HvGroup H where
  /-- Commutativity `x ∘ y = y ∘ x` of the hyperoperation. -/
  hop_comm : ∀ x y : H, hop x y = hop y x

/-- Every `MartyHypergroup` (from `CanonicalHypergroup.Defs`) is canonically an `HvGroup`. -/
instance (priority := 100) instHvGroupOfMartyHypergroup (H : Type*) [MartyHypergroup H] :
    HvGroup H where
  toHypergroupoid := ‹MartyHypergroup H›.toHypergroupoid
  hop_weak_assoc :=
    IsTotal.isWeakAssoc_of_isAssoc (Hypergroupoid.isTotal H) (Semihypergroup.isAssoc H)
  reprod_left := MartyHypergroup.hopLeft_univ
  reprod_right := MartyHypergroup.hopRight_univ

namespace HvGroup
section API
variable (H : Type*) [HvGroup H]

/-- Every `HvGroup` satisfies `Hyperop.IsWeakAssoc` on `Hypergroupoid.hop`. -/
theorem isWeakAssoc : IsWeakAssoc (Hypergroupoid.hop (H := H)) :=
  HvGroup.hop_weak_assoc

/-- Every `HvGroup` satisfies `Hyperop.IsReproductive` on `Hypergroupoid.hop`. -/
theorem isReproductive : IsReproductive (Hypergroupoid.hop (H := H)) :=
  fun a ↦ ⟨HvGroup.reprod_left a, HvGroup.reprod_right a⟩

/-- Every `HvGroup` satisfies `Hyperop.IsHvGroup` on `Hypergroupoid.hop`. -/
theorem isHvGroup : IsHvGroup (Hypergroupoid.hop (H := H)) :=
  ⟨Hypergroupoid.hop_nonempty, HvGroup.hop_weak_assoc,
    fun a ↦ ⟨HvGroup.reprod_left a, HvGroup.reprod_right a⟩⟩

end API

/-- Additive `AddHvGroup` view of any `HvGroup H`. -/
@[expose, reducible] def toAddHvGroup (H : Type*) [HvGroup H] : AddHvGroup H where
  hadd := Hypergroupoid.hop
  hadd_nonempty := Hypergroupoid.hop_nonempty
  hadd_weakAssoc := HvGroup.hop_weak_assoc
  reprod_left := HvGroup.reprod_left
  reprod_right := HvGroup.reprod_right

end HvGroup

namespace CommHvGroup
variable (H : Type*) [CommHvGroup H]

/-- Every `CommHvGroup` satisfies `Hyperop.IsComm` on `Hypergroupoid.hop`. -/
theorem isComm : IsComm (Hypergroupoid.hop (H := H)) :=
  CommHvGroup.hop_comm

/-- Every `CommHvGroup` satisfies `Hyperop.IsCommHvGroup` on `Hypergroupoid.hop`. -/
theorem isCommHvGroup : IsCommHvGroup (Hypergroupoid.hop (H := H)) :=
  ⟨HvGroup.isHvGroup H, CommHvGroup.hop_comm⟩

end CommHvGroup

/-- A bundled $H_v$-subgroup (subhypergroup) of `(H, Hypergroupoid.hop)`: a nonempty subset
satisfying internal two-sided reproduction `a ∘ K = K = K ∘ a` for all `a ∈ K`. -/
@[ext] structure HvSubgroup (H : Type*) [Hypergroupoid H] where
  /-- Underlying subset of elements of `H`. -/
  carrier : Set H
  /-- Nonemptiness of the underlying subset. -/
  nonempty' : carrier.Nonempty
  /-- Internal left reproduction `a ∘ K = K` for all `a ∈ K`. -/
  hopLeft_eq' : ∀ a ∈ carrier, hopLeft Hypergroupoid.hop a carrier = carrier
  /-- Internal right reproduction `K ∘ a = K` for all `a ∈ K`. -/
  hopRight_eq' : ∀ a ∈ carrier, hopRight Hypergroupoid.hop carrier a = carrier

namespace HvSubgroup

section Basic
variable {H : Type*} [Hypergroupoid H] {K K₁ K₂ : HvSubgroup H} {x : H}

/-- `SetLike` coercion from `HvSubgroup H` to `Set H`. -/
instance instSetLike : SetLike (HvSubgroup H) H where
  coe := HvSubgroup.carrier
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

/-- Partial order on `HvSubgroup H` by subset inclusion. -/
instance instPartialOrder : PartialOrder (HvSubgroup H) := PartialOrder.ofSetLike _

/-- Membership in `K.carrier` equals membership in `K`. -/
@[simp, grind =] theorem mem_carrier : x ∈ K.carrier ↔ x ∈ K := Iff.rfl

/-- Coercion to `Set H` is injective on `HvSubgroup H`. -/
theorem coe_eq_coe : (K₁ : Set H) = K₂ ↔ K₁ = K₂ := SetLike.coe_set_eq

/-- Every $H_v$-subgroup is nonempty. -/
theorem nonempty (K : HvSubgroup H) : (K : Set H).Nonempty := K.nonempty'

/-- Every `HvSubgroup H` is nonempty as a subtype. -/
instance instNonempty (K : HvSubgroup H) : Nonempty K := K.nonempty.to_subtype

/-- Left reproduction `a ∘ K = K` inside a bundled `HvSubgroup H`. -/
theorem hopLeft_eq (K : HvSubgroup H) {a : H} (ha : a ∈ K) :
    hopLeft Hypergroupoid.hop a (K : Set H) = K := K.hopLeft_eq' a ha

/-- Right reproduction `K ∘ a = K` inside a bundled `HvSubgroup H`. -/
theorem hopRight_eq (K : HvSubgroup H) {a : H} (ha : a ∈ K) :
    hopRight Hypergroupoid.hop (K : Set H) a = K := K.hopRight_eq' a ha

/-- Every `HvSubgroup H` satisfies `Hyperop.IsHvSubgroup` on its carrier. -/
theorem isHvSubgroup (K : HvSubgroup H) :
    IsHvSubgroup Hypergroupoid.hop (K : Set H) :=
  ⟨K.nonempty, fun _ ha ↦ ⟨K.hopLeft_eq ha, K.hopRight_eq ha⟩⟩

/-- Every `HvSubgroup H` satisfies `Hyperop.IsSubhypergroup` on its carrier. -/
theorem isSubhypergroup (K : HvSubgroup H) :
    IsSubhypergroup Hypergroupoid.hop (K : Set H) :=
  K.isHvSubgroup.isSubhypergroup

/-- Every $H_v$-subgroup is closed under `Hypergroupoid.hop`. -/
theorem hop_subset (K : HvSubgroup H) {a b : H} (ha : a ∈ K) (hb : b ∈ K) :
    Hypergroupoid.hop a b ⊆ (K : Set H) := K.isHvSubgroup.hop_subset ha hb

/-- Every `HvSubgroup H` is setwise idempotent: `hopSet Hypergroupoid.hop K K = K`. -/
theorem hopSet_self (K : HvSubgroup H) :
    hopSet Hypergroupoid.hop (K : Set H) K = K := K.isHvSubgroup.hopSet_self

/-- Every `HvSubgroup H` satisfies `Hypergroupoid.IsSubsemihypergroup` on its carrier. -/
theorem isSubsemihypergroup (K : HvSubgroup H) :
    Hypergroupoid.IsSubsemihypergroup (K : Set H) :=
  fun _ ha _ hb ↦ K.hop_subset ha hb

/-- Construct an `HvSubgroup H` from a subset `K` satisfying `Hyperop.IsHvSubgroup`. -/
@[expose] def ofIsHvSubgroup (K : Set H) (hK : IsHvSubgroup Hypergroupoid.hop K) :
    HvSubgroup H where
  carrier := K
  nonempty' := hK.nonempty
  hopLeft_eq' _ ha := hK.hopLeft_eq ha
  hopRight_eq' _ ha := hK.hopRight_eq ha

/-- Coercion of `HvSubgroup.ofIsHvSubgroup K hK` recovers `K`. -/
@[simp] theorem coe_ofIsHvSubgroup (K : Set H)
    (hK : IsHvSubgroup Hypergroupoid.hop K) :
    (ofIsHvSubgroup K hK : Set H) = K := rfl

/-- Membership in `HvSubgroup.ofIsHvSubgroup K hK` agrees with membership in `K`. -/
@[simp, grind =] theorem mem_ofIsHvSubgroup {K : Set H}
    {hK : IsHvSubgroup Hypergroupoid.hop K} {x : H} :
    x ∈ ofIsHvSubgroup K hK ↔ x ∈ K := Iff.rfl

/-- Restricted `Hypergroupoid` structure on any $H_v$-subgroup `K : HvSubgroup H`. -/
instance instHypergroupoid (K : HvSubgroup H) : Hypergroupoid K where
  hop := restrictHop Hypergroupoid.hop (K : Set H)
  hop_nonempty := K.isHvSubgroup.isTotal_restrict Hypergroupoid.hop_nonempty

/-- Definitional formula for restricted hyperoperation on `K : HvSubgroup H`. -/
lemma hop_def (K : HvSubgroup H) (x y : K) :
    Hypergroupoid.hop x y = restrictHop Hypergroupoid.hop (K : Set H) x y := rfl

/-- Membership characterization for restricted hyperoperation on `K : HvSubgroup H`. -/
@[simp, grind =] theorem mem_hop_iff {K : HvSubgroup H} {x y z : K} :
    z ∈ Hypergroupoid.hop x y ↔ (z : H) ∈ Hypergroupoid.hop (x : H) (y : H) := Iff.rfl

end Basic

/-- View any `HvSubgroup H` as an `AddHvSubgroup H` under `HvGroup.toAddHvGroup H`. -/
@[expose] def toAddHvSubgroup {H : Type*} [HvGroup H] (K : HvSubgroup H) :
    @AddHvSubgroup H (HvGroup.toAddHvGroup H).toHyperAdd :=
  let _ : HyperAdd H := (HvGroup.toAddHvGroup H).toHyperAdd
  @AddHvSubgroup.ofIsAddSubhypergroup H _ (K : Set H)
    ((isAddSubhypergroup_def (H := H) (K : Set H)).mpr K.isSubhypergroup)

/-- The improper top $H_v$-subgroup `⊤ = Set.univ` of any nonempty `HvGroup H`. -/
instance instTop {H : Type*} [HvGroup H] [Nonempty H] : Top (HvSubgroup H) where
  top := ofIsHvSubgroup Set.univ (isHvSubgroup_univ (HvGroup.isReproductive H))

/-- The underlying set of the improper top $H_v$-subgroup `⊤` is `Set.univ`. -/
@[simp] theorem coe_top {H : Type*} [HvGroup H] [Nonempty H] :
    ((⊤ : HvSubgroup H) : Set H) = Set.univ := rfl

/-- Every element of a nonempty `HvGroup H` belongs to `⊤`. -/
@[simp] theorem mem_top {H : Type*} [HvGroup H] [Nonempty H] (x : H) :
    x ∈ (⊤ : HvSubgroup H) := trivial

/-- Every `HvSubgroup H` of an `HvGroup H` inherits a bundled `HvGroup` structure. -/
@[expose, instance_reducible] def toHvGroup {H : Type*} [HvGroup H] (K : HvSubgroup H) :
    HvGroup K where
  toHypergroupoid := K.instHypergroupoid
  hop_weak_assoc :=
    (K.isHvSubgroup.isHvGroup_restrict Hypergroupoid.hop_nonempty HvGroup.hop_weak_assoc).2.1
  reprod_left a :=
    ((K.isHvSubgroup.isHvGroup_restrict Hypergroupoid.hop_nonempty HvGroup.hop_weak_assoc).2.2 a).1
  reprod_right a :=
    ((K.isHvSubgroup.isHvGroup_restrict Hypergroupoid.hop_nonempty HvGroup.hop_weak_assoc).2.2 a).2

/-- Canonical `HvGroup` instance on any `HvSubgroup H` of an `HvGroup H`. -/
instance instHvGroup {H : Type*} [HvGroup H] (K : HvSubgroup H) : HvGroup K :=
  K.toHvGroup

end HvSubgroup

/-- A bundled closed $H_v$-subgroup of `(H, Hypergroupoid.hop)`: an $H_v$-subgroup closed under
left and right hyperdivision (`b ∈ a ∘ x → x ∈ K` and `b ∈ x ∘ a → x ∈ K`). -/
@[ext] structure ClosedHvSubgroup (H : Type*) [Hypergroupoid H] extends HvSubgroup H where
  /-- Right closedness (closure under left hyperdivision `a \ b ⊆ K`). -/
  mem_of_mem_hop_left' : ∀ {a b x : H}, a ∈ carrier → b ∈ carrier →
    b ∈ Hypergroupoid.hop a x → x ∈ carrier
  /-- Left closedness (closure under right hyperdivision `b / a ⊆ K`). -/
  mem_of_mem_hop_right' : ∀ {a b x : H}, a ∈ carrier → b ∈ carrier →
    b ∈ Hypergroupoid.hop x a → x ∈ carrier

namespace ClosedHvSubgroup

section Basic
variable {H : Type*} [Hypergroupoid H] {K K₁ K₂ : ClosedHvSubgroup H} {x : H}

/-- `SetLike` coercion from `ClosedHvSubgroup H` to `Set H`. -/
instance instSetLike : SetLike (ClosedHvSubgroup H) H where
  coe K := K.carrier
  coe_injective K₁ K₂ h := by
    cases K₁ with | mk s₁ _ _ => cases K₂ with | mk s₂ _ _ =>
      congr
      exact SetLike.coe_injective h

/-- Partial order on `ClosedHvSubgroup H` by subset inclusion. -/
instance instPartialOrder : PartialOrder (ClosedHvSubgroup H) := PartialOrder.ofSetLike _

/-- Membership in `K.toHvSubgroup` equals membership in `K`. -/
@[simp, grind =] theorem mem_toHvSubgroup : x ∈ K.toHvSubgroup ↔ x ∈ K := Iff.rfl

/-- Membership in `K.carrier` equals membership in `K`. -/
theorem mem_carrier : x ∈ K.carrier ↔ x ∈ K := Iff.rfl

/-- Coercion to `Set H` is injective on `ClosedHvSubgroup H`. -/
theorem coe_eq_coe : (K₁ : Set H) = K₂ ↔ K₁ = K₂ := SetLike.coe_set_eq

/-- Coercion of `K.toHvSubgroup` to `Set H` agrees with `(K : Set H)`. -/
@[simp] theorem coe_toHvSubgroup (K : ClosedHvSubgroup H) :
    (K.toHvSubgroup : Set H) = K := rfl

/-- Every closed $H_v$-subgroup is nonempty. -/
theorem nonempty (K : ClosedHvSubgroup H) : (K : Set H).Nonempty := K.nonempty'

/-- Every `ClosedHvSubgroup H` is nonempty as a subtype. -/
instance instNonempty (K : ClosedHvSubgroup H) : Nonempty K := K.nonempty.to_subtype

/-- Right closedness (closure under left hyperdivision `a \ b ⊆ K`). -/
theorem mem_of_mem_hop_left (K : ClosedHvSubgroup H) {a b x : H}
    (ha : a ∈ K) (hb : b ∈ K) (h : b ∈ Hypergroupoid.hop a x) : x ∈ K :=
  K.mem_of_mem_hop_left' ha hb h

/-- Left closedness (closure under right hyperdivision `b / a ⊆ K`). -/
theorem mem_of_mem_hop_right (K : ClosedHvSubgroup H) {a b x : H}
    (ha : a ∈ K) (hb : b ∈ K) (h : b ∈ Hypergroupoid.hop x a) : x ∈ K :=
  K.mem_of_mem_hop_right' ha hb h

/-- Every `ClosedHvSubgroup H` satisfies `Hyperop.IsClosedHvSubgroup` on its carrier. -/
theorem isClosedHvSubgroup (K : ClosedHvSubgroup H) :
    IsClosedHvSubgroup Hypergroupoid.hop (K : Set H) :=
  ⟨K.toHvSubgroup.isHvSubgroup, fun _ ha _ hb _ ↦
    ⟨K.mem_of_mem_hop_left ha hb, K.mem_of_mem_hop_right ha hb⟩⟩

/-- Construct a `ClosedHvSubgroup H` from a subset `K` satisfying
`Hyperop.IsClosedHvSubgroup`. -/
@[expose] def ofIsClosedHvSubgroup (K : Set H)
    (hK : IsClosedHvSubgroup Hypergroupoid.hop K) : ClosedHvSubgroup H where
  toHvSubgroup := HvSubgroup.ofIsHvSubgroup K hK.isHvSubgroup
  mem_of_mem_hop_left' ha hb h := hK.mem_of_mem_hop_left ha hb h
  mem_of_mem_hop_right' ha hb h := hK.mem_of_mem_hop_right ha hb h

/-- Coercion of `ClosedHvSubgroup.ofIsClosedHvSubgroup K hK` recovers `K`. -/
@[simp] theorem coe_ofIsClosedHvSubgroup (K : Set H)
    (hK : IsClosedHvSubgroup Hypergroupoid.hop K) :
    (ofIsClosedHvSubgroup K hK : Set H) = K := rfl

/-- Membership in `ClosedHvSubgroup.ofIsClosedHvSubgroup K hK` agrees with membership in `K`. -/
@[simp, grind =] theorem mem_ofIsClosedHvSubgroup {K : Set H}
    {hK : IsClosedHvSubgroup Hypergroupoid.hop K} {x : H} :
    x ∈ ofIsClosedHvSubgroup K hK ↔ x ∈ K := Iff.rfl

/-- Binary intersection of two closed $H_v$-subgroups whenever their intersection is nonempty. -/
@[expose] def inter (K₁ K₂ : ClosedHvSubgroup H) (hne : ((K₁ : Set H) ∩ K₂).Nonempty) :
    ClosedHvSubgroup H :=
  ofIsClosedHvSubgroup ((K₁ : Set H) ∩ K₂)
    (K₁.isClosedHvSubgroup.inter K₂.isClosedHvSubgroup hne)

/-- Underlying carrier of `ClosedHvSubgroup.inter`. -/
@[simp] theorem coe_inter (K₁ K₂ : ClosedHvSubgroup H) (hne : ((K₁ : Set H) ∩ K₂).Nonempty) :
    (K₁.inter K₂ hne : Set H) = (K₁ : Set H) ∩ K₂ := rfl

/-- Restricted `Hypergroupoid` structure on any `ClosedHvSubgroup H`. -/
instance instHypergroupoid (K : ClosedHvSubgroup H) : Hypergroupoid K where
  hop := restrictHop Hypergroupoid.hop (K : Set H)
  hop_nonempty := K.toHvSubgroup.isHvSubgroup.isTotal_restrict Hypergroupoid.hop_nonempty

end Basic

/-- The improper top closed $H_v$-subgroup `⊤ = Set.univ` of any nonempty `HvGroup H`. -/
instance instTop {H : Type*} [HvGroup H] [Nonempty H] : Top (ClosedHvSubgroup H) where
  top := ofIsClosedHvSubgroup Set.univ (isClosedHvSubgroup_univ (HvGroup.isReproductive H))

/-- The underlying set of the improper top closed $H_v$-subgroup `⊤` is `Set.univ`. -/
@[simp] theorem coe_top {H : Type*} [HvGroup H] [Nonempty H] :
    ((⊤ : ClosedHvSubgroup H) : Set H) = Set.univ := rfl

/-- Every element of a nonempty `HvGroup H` belongs to `⊤ : ClosedHvSubgroup H`. -/
@[simp] theorem mem_top {H : Type*} [HvGroup H] [Nonempty H] (x : H) :
    x ∈ (⊤ : ClosedHvSubgroup H) := trivial

/-- Canonical `HvGroup` instance on any `ClosedHvSubgroup H` of an `HvGroup H`. -/
instance instHvGroup {H : Type*} [HvGroup H] (K : ClosedHvSubgroup H) : HvGroup K where
  toHypergroupoid := K.instHypergroupoid
  hop_weak_assoc :=
    (K.isClosedHvSubgroup.isHvGroup_restrict Hypergroupoid.hop_nonempty HvGroup.hop_weak_assoc).2.1
  reprod_left a :=
    ((K.isClosedHvSubgroup.isHvGroup_restrict
      Hypergroupoid.hop_nonempty HvGroup.hop_weak_assoc).2.2 a).1
  reprod_right a :=
    ((K.isClosedHvSubgroup.isHvGroup_restrict
      Hypergroupoid.hop_nonempty HvGroup.hop_weak_assoc).2.2 a).2

end ClosedHvSubgroup

/-! ### Section 3: Nontrivial Finite Separation Witnesses -/

private lemma reprod_of_fin3_mem (op : Fin 3 → Fin 3 → Set (Fin 3))
    (hL : ∀ a x : Fin 3, x ∈ op a 0 ∨ x ∈ op a 1 ∨ x ∈ op a 2)
    (hR : ∀ a x : Fin 3, x ∈ op 0 a ∨ x ∈ op 1 a ∨ x ∈ op 2 a) (a : Fin 3) :
    hopLeft op a Set.univ = Set.univ ∧ hopRight op Set.univ a = Set.univ := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · rcases hL a x with h | h | h
    · exact mem_hopLeft_iff.mpr ⟨0, trivial, h⟩
    · exact mem_hopLeft_iff.mpr ⟨1, trivial, h⟩
    · exact mem_hopLeft_iff.mpr ⟨2, trivial, h⟩
  · rcases hR a x with h | h | h
    · exact mem_hopRight_iff.mpr ⟨0, trivial, h⟩
    · exact mem_hopRight_iff.mpr ⟨1, trivial, h⟩
    · exact mem_hopRight_iff.mpr ⟨2, trivial, h⟩

private def nonAssocHvOp (a b : Fin 3) : Set (Fin 3) :=
  if a = 0 ∧ b = 0 then {0, 1}
  else if a = 2 ∧ b = 0 then {2}
  else if a = 0 ∧ b = 2 then {2}
  else {0, 1, 2}

private lemma nonAssocHvOp_comm (a b : Fin 3) : nonAssocHvOp a b = nonAssocHvOp b a := by
  fin_cases a <;> fin_cases b <;> simp [nonAssocHvOp, Set.pair_comm]

private lemma nonAssocHvOp_total (a b : Fin 3) : (nonAssocHvOp a b).Nonempty := by
  fin_cases a <;> fin_cases b <;> simp [nonAssocHvOp]

private lemma nonAssocHvOp_weak_assoc (a b c : Fin 3) :
    (hopLeft nonAssocHvOp a (nonAssocHvOp b c) ∩
      hopRight nonAssocHvOp (nonAssocHvOp a b) c).Nonempty := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [nonAssocHvOp, hopLeft_def, hopRight_def]

private lemma nonAssocHvOp_reprod (a : Fin 3) :
    hopLeft nonAssocHvOp a Set.univ = Set.univ ∧
      hopRight nonAssocHvOp Set.univ a = Set.univ :=
  reprod_of_fin3_mem nonAssocHvOp
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonAssocHvOp])
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonAssocHvOp]) a

/-- Nontrivial commutative $H_v$-group witness that is not associative: on `Fin 3`, there exists a
commutative $H_v$-group hyperoperation failing associativity at `(0, 0, 2)`. -/
theorem exists_isHvGroup_not_isAssoc :
    ∃ op : Fin 3 → Fin 3 → Set (Fin 3), IsCommHvGroup op ∧ ¬ IsAssoc op := by
  refine ⟨nonAssocHvOp,
    ⟨⟨nonAssocHvOp_total, nonAssocHvOp_weak_assoc, nonAssocHvOp_reprod⟩, nonAssocHvOp_comm⟩, ?_⟩
  intro hass
  have h0 : (0 : Fin 3) ∈ hopRight nonAssocHvOp (nonAssocHvOp 0 0) 2 :=
    mem_hopRight_iff.mpr ⟨1, by simp [nonAssocHvOp], by simp [nonAssocHvOp]⟩
  rw [hass 0 0 2, mem_hopLeft_iff] at h0
  rcases h0 with ⟨v, hv, h0v⟩
  fin_cases v <;> simp [nonAssocHvOp] at hv h0v

private def nonCommHvOp (a b : Fin 3) : Set (Fin 3) :=
  if a = 0 ∧ b = 1 then {0}
  else {0, 1, 2}

private lemma nonCommHvOp_total (a b : Fin 3) : (nonCommHvOp a b).Nonempty := by
  fin_cases a <;> fin_cases b <;> simp [nonCommHvOp]

private lemma nonCommHvOp_weak_assoc (a b c : Fin 3) :
    (hopLeft nonCommHvOp a (nonCommHvOp b c) ∩
      hopRight nonCommHvOp (nonCommHvOp a b) c).Nonempty := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [nonCommHvOp, hopLeft_def, hopRight_def]

private lemma nonCommHvOp_reprod (a : Fin 3) :
    hopLeft nonCommHvOp a Set.univ = Set.univ ∧
      hopRight nonCommHvOp Set.univ a = Set.univ :=
  reprod_of_fin3_mem nonCommHvOp
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonCommHvOp])
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonCommHvOp]) a

/-- Nontrivial non-commutative $H_v$-group witness: on `Fin 3`, there exists an $H_v$-group
hyperoperation with `op 0 1 ≠ op 1 0`. -/
theorem exists_isHvGroup_not_isComm :
    ∃ op : Fin 3 → Fin 3 → Set (Fin 3), IsHvGroup op ∧ ¬ IsComm op := by
  refine ⟨nonCommHvOp, ⟨nonCommHvOp_total, nonCommHvOp_weak_assoc, nonCommHvOp_reprod⟩, ?_⟩
  intro hcomm
  have hmem : (1 : Fin 3) ∈ nonCommHvOp 1 0 := by simp [nonCommHvOp]
  rw [← hcomm 0 1] at hmem
  simp [nonCommHvOp] at hmem

private def nonReprodSubOp (a b : Fin 3) : Set (Fin 3) :=
  if a = 2 ∨ b = 2 then {0, 1, 2} else {0}

private lemma nonReprodSubOp_total (a b : Fin 3) : (nonReprodSubOp a b).Nonempty := by
  fin_cases a <;> fin_cases b <;> simp [nonReprodSubOp]

private lemma nonReprodSubOp_assoc (a b c : Fin 3) :
    hopRight nonReprodSubOp (nonReprodSubOp a b) c =
      hopLeft nonReprodSubOp a (nonReprodSubOp b c) := by
  ext z
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases z <;>
    simp [nonReprodSubOp, hopRight_def, hopLeft_def]

private lemma nonReprodSubOp_reprod (a : Fin 3) :
    hopLeft nonReprodSubOp a Set.univ = Set.univ ∧
      hopRight nonReprodSubOp Set.univ a = Set.univ :=
  reprod_of_fin3_mem nonReprodSubOp
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonReprodSubOp])
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonReprodSubOp]) a

/-- Strict separation between nonempty subsemihypergroups and $H_v$-subgroups: on `Fin 3`, there
exists a commutative Marty hypergroup (hence $H_v$-group) and a nonempty subsemihypergroup
`K = {0, 1}` (closed under `op`) that is not an $H_v$-subgroup (`0 ∘ K = {0} ≠ K`). -/
theorem exists_subsemihypergroup_not_isHvSubgroup :
    ∃ (op : Fin 3 → Fin 3 → Set (Fin 3)) (K : Set (Fin 3)),
      IsMartyHypergroup op ∧ IsComm op ∧
        K.Nonempty ∧ (∀ a ∈ K, ∀ b ∈ K, op a b ⊆ K) ∧
        ¬ IsHvSubgroup op K := by
  refine ⟨nonReprodSubOp, {0, 1},
    ⟨nonReprodSubOp_total, nonReprodSubOp_assoc, nonReprodSubOp_reprod⟩,
    fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [nonReprodSubOp],
    ⟨0, by simp⟩, fun a ha b hb z hz ↦ ?_, ?_⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [nonReprodSubOp] at hz <;> simp [hz]
  · intro hsub
    have h1 : (1 : Fin 3) ∈ hopLeft nonReprodSubOp 0 ({0, 1} : Set (Fin 3)) :=
      (hsub.hopLeft_eq (a := 0) (by simp)).symm ▸ (by simp)
    rcases mem_hopLeft_iff.mp h1 with ⟨b, hb, h1b⟩
    rcases hb with rfl | rfl <;> simp [nonReprodSubOp] at h1b

private def nonClosedSubOp (a b : Fin 3) : Set (Fin 3) :=
  if a = 0 ∧ b = 0 then {0} else {0, 1, 2}

private lemma nonClosedSubOp_total (a b : Fin 3) : (nonClosedSubOp a b).Nonempty := by
  fin_cases a <;> fin_cases b <;> simp [nonClosedSubOp]

private lemma nonClosedSubOp_assoc (a b c : Fin 3) :
    hopRight nonClosedSubOp (nonClosedSubOp a b) c =
      hopLeft nonClosedSubOp a (nonClosedSubOp b c) := by
  ext z
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases z <;>
    simp [nonClosedSubOp, hopRight_def, hopLeft_def]

private lemma nonClosedSubOp_reprod (a : Fin 3) :
    hopLeft nonClosedSubOp a Set.univ = Set.univ ∧
      hopRight nonClosedSubOp Set.univ a = Set.univ :=
  reprod_of_fin3_mem nonClosedSubOp
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonClosedSubOp])
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonClosedSubOp]) a

/-- Strict separation between $H_v$-subgroups and closed $H_v$-subgroups: on `Fin 3`, there
exists a commutative Marty hypergroup (hence $H_v$-group) possessing an $H_v$-subgroup `K = {0}`
that is not closed (since `0 ∈ 0 ∘ 1` with `0 ∈ K` while `1 ∉ K`). -/
theorem exists_isHvSubgroup_not_isClosedHvSubgroup :
    ∃ (op : Fin 3 → Fin 3 → Set (Fin 3)) (K : Set (Fin 3)),
      IsMartyHypergroup op ∧ IsComm op ∧ IsHvSubgroup op K ∧ ¬ IsClosedHvSubgroup op K := by
  refine ⟨nonClosedSubOp, {0},
    ⟨nonClosedSubOp_total, nonClosedSubOp_assoc, nonClosedSubOp_reprod⟩,
    fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [nonClosedSubOp], ?_, ?_⟩
  · refine ⟨⟨0, rfl⟩, fun a ha ↦ ?_⟩
    rcases ha with rfl
    exact ⟨by simp [nonClosedSubOp], by simp [nonClosedSubOp]⟩
  · intro hcl
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) :=
      hcl.mem_of_mem_hop_left (a := 0) (b := 0) rfl rfl (by simp [nonClosedSubOp])
    simp at h1

private def fin4Level : Fin 4 → Set (Fin 4)
  | 0 => {0}
  | 1 => {0}
  | 2 => {0, 1, 2}
  | 3 => {0, 1, 3}

private lemma zero_mem_fin4Level (x : Fin 4) : (0 : Fin 4) ∈ fin4Level x := by
  fin_cases x <;> simp [fin4Level]

private lemma biUnion_fin4Level (x : Fin 4) :
    (⋃ v ∈ fin4Level x, fin4Level v) = fin4Level x := by
  ext z
  fin_cases x <;> fin_cases z <;> simp [fin4Level]

private def nonInterSubOp (a b : Fin 4) : Set (Fin 4) :=
  fin4Level a ∪ fin4Level b

private lemma nonInterSubOp_total (a b : Fin 4) : (nonInterSubOp a b).Nonempty :=
  ⟨0, Or.inl (zero_mem_fin4Level a)⟩

private lemma hopLeft_nonInterSubOp (a : Fin 4) {B : Set (Fin 4)} (hB : B.Nonempty) :
    hopLeft nonInterSubOp a B = fin4Level a ∪ ⋃ v ∈ B, fin4Level v := by
  ext z
  simp only [mem_hopLeft_iff, nonInterSubOp, Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨v, hv, hz | hz⟩
    · exact Or.inl hz
    · exact Or.inr ⟨v, hv, hz⟩
  · rintro (hz | ⟨v, hv, hz⟩)
    · rcases hB with ⟨v, hv⟩
      exact ⟨v, hv, Or.inl hz⟩
    · exact ⟨v, hv, Or.inr hz⟩

private lemma hopRight_nonInterSubOp {A : Set (Fin 4)} (hA : A.Nonempty) (c : Fin 4) :
    hopRight nonInterSubOp A c = (⋃ u ∈ A, fin4Level u) ∪ fin4Level c := by
  ext z
  simp only [mem_hopRight_iff, nonInterSubOp, Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨u, hu, hz | hz⟩
    · exact Or.inl ⟨u, hu, hz⟩
    · exact Or.inr hz
  · rintro (⟨u, hu, hz⟩ | hz)
    · exact ⟨u, hu, Or.inl hz⟩
    · rcases hA with ⟨u, hu⟩
      exact ⟨u, hu, Or.inr hz⟩

private lemma nonInterSubOp_assoc (a b c : Fin 4) :
    hopRight nonInterSubOp (nonInterSubOp a b) c =
      hopLeft nonInterSubOp a (nonInterSubOp b c) := by
  rw [hopRight_nonInterSubOp (nonInterSubOp_total a b),
    hopLeft_nonInterSubOp a (nonInterSubOp_total b c)]
  simp only [nonInterSubOp, Set.biUnion_union, biUnion_fin4Level, Set.union_assoc]

private lemma nonInterSubOp_reprod (a : Fin 4) :
    hopLeft nonInterSubOp a Set.univ = Set.univ ∧
      hopRight nonInterSubOp Set.univ a = Set.univ := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · fin_cases x
    · exact mem_hopLeft_iff.mpr ⟨2, trivial, by simp [nonInterSubOp, fin4Level]⟩
    · exact mem_hopLeft_iff.mpr ⟨2, trivial, by simp [nonInterSubOp, fin4Level]⟩
    · exact mem_hopLeft_iff.mpr ⟨2, trivial, by simp [nonInterSubOp, fin4Level]⟩
    · exact mem_hopLeft_iff.mpr ⟨3, trivial, by simp [nonInterSubOp, fin4Level]⟩
  · fin_cases x
    · exact mem_hopRight_iff.mpr ⟨2, trivial, by simp [nonInterSubOp, fin4Level]⟩
    · exact mem_hopRight_iff.mpr ⟨2, trivial, by simp [nonInterSubOp, fin4Level]⟩
    · exact mem_hopRight_iff.mpr ⟨2, trivial, by simp [nonInterSubOp, fin4Level]⟩
    · exact mem_hopRight_iff.mpr ⟨3, trivial, by simp [nonInterSubOp, fin4Level]⟩

/-- Strict separation of intersection closure: on `Fin 4`, there exists a commutative Marty
hypergroup (hence $H_v$-group) with two $H_v$-subgroups `K₁ = {0, 1, 2}` and `K₂ = {0, 1, 3}`
whose nonempty intersection `{0, 1}` is not an $H_v$-subgroup (contrasting with
`IsClosedHvSubgroup.inter`). -/
theorem exists_isHvSubgroup_inter_not_isHvSubgroup :
    ∃ (op : Fin 4 → Fin 4 → Set (Fin 4)) (K₁ K₂ : Set (Fin 4)),
      IsMartyHypergroup op ∧ IsComm op ∧
        IsHvSubgroup op K₁ ∧ IsHvSubgroup op K₂ ∧
        (K₁ ∩ K₂).Nonempty ∧ ¬ IsHvSubgroup op (K₁ ∩ K₂) := by
  refine ⟨nonInterSubOp, {0, 1, 2}, {0, 1, 3},
    ⟨nonInterSubOp_total, nonInterSubOp_assoc, nonInterSubOp_reprod⟩,
    fun a b ↦ by simp [nonInterSubOp, Set.union_comm], ?_, ?_, ⟨0, by simp⟩, ?_⟩
  · refine ⟨⟨0, by simp⟩, fun a ha ↦ ⟨?_, ?_⟩⟩
    · ext z
      rcases ha with rfl | rfl | rfl <;> fin_cases z <;>
        simp [nonInterSubOp, fin4Level, hopLeft_def]
    · ext z
      rcases ha with rfl | rfl | rfl <;> fin_cases z <;>
        simp [nonInterSubOp, fin4Level, hopRight_def]
  · refine ⟨⟨0, by simp⟩, fun a ha ↦ ⟨?_, ?_⟩⟩
    · ext z
      rcases ha with rfl | rfl | rfl <;> fin_cases z <;>
        simp [nonInterSubOp, fin4Level, hopLeft_def]
    · ext z
      rcases ha with rfl | rfl | rfl <;> fin_cases z <;>
        simp [nonInterSubOp, fin4Level, hopRight_def]
  · intro hsub
    have h1 : (1 : Fin 4) ∈ hopLeft nonInterSubOp 0 (({0, 1, 2} : Set (Fin 4)) ∩ {0, 1, 3}) :=
      (hsub.hopLeft_eq (a := 0) (by simp)).symm ▸ (by simp)
    rcases mem_hopLeft_iff.mp h1 with ⟨b, hb, h1b⟩
    fin_cases b <;> simp [nonInterSubOp, fin4Level] at hb h1b

end Hyperop

end
