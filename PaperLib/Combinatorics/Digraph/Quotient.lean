module

public import PaperLib.Combinatorics.Digraph.Twin
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.Quiver.Push
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Tactic.FinCases

/-!
# Quotient Digraphs, Twin Reduction, and Twin-Class Automorphisms

This module develops isolated vertices, general relation and setoid quotient digraphs,
automorphism-orbit quotients with inherited quotient group actions and coarsening coherence,
the classical twin quotient `Digraph.twinQuotient`, the twin automorphism subgroup
`Digraph.twinAutSubgroup`, a converse symmetry criterion for twin equivalence, and concrete
separating witnesses on `Fin 2`, `Fin 3`, and `Fin 4`:

1. **Isolated vertices (`Digraph.IsIsolated`)**: vertices without outgoing or incoming arcs,
   neighborhood-set characterization, bridge to `SimpleGraph.IsIsolated` (with self-loop guard on
   `toSimpleGraphInclusive`), twin equivalence, reversal and isomorphism invariance.
2. **Relation and setoid quotients (`Digraph.quotient`, `Digraph.quotientSetoid`)**: quotient
   digraphs on `Quot r` and `Quotient s`, canonical surjective homomorphisms, empty and converse
   laws, universal homomorphic lifting, and bridges to Mathlib's `SimpleGraph.map` and
   `Quiver.Push` (`Quiver.PushQuiver`, `Quiver.Push.of`, `Quiver.Push.lift`).
3. **Automorphism-orbit quotients (`Digraph.orbitQuotient`)**: quotients by `MulAction.orbitRel`,
   trivial-subgroup isomorphism `D.orbitQuotient ⊥ ≃ D`, inherited action `orbitQuotientActHom`,
   coarsening `orbitQuotientHomOfLe`, and general/normal coherence isomorphisms.
4. **Classical twin quotient (`Digraph.TwinClass`, `Digraph.twinQuotient`)**: twin-class partition
   API, exact adjacency `D.twinQuotient.Adj ⟦u⟧ ⟦v⟧ ↔ D.Adj u v`, unconditional twin-freeness,
   looplessness invariance, and uniqueness of isolated classes.
5. **Twin-class permutation subgroups and converse criterion**: `twinClassPerm`, `twinClassAut`,
   `twinAutSubgroup` (`Normal`), `twinAutSubgroupEquiv`, `iSupIndep_twinClassAut`, finite
   `twinAutSubgroup_eq_iSup`, `orbitQuotientTwinAutIso`, injectivity of `twinQuotientActHom`, and
   `Subgroup.noncommPiCoprod` splitting.
6. **Concrete witnesses on `Fin 2`, `Fin 3`, and `Fin 4`**: collapse of `⊥` vs preservation of
   `0 → 1`, nontrivial `twinAutSubgroup`, and non-injective `orbitQuotientActHom` on `K_{2,2}`.

## Main declarations

- `Digraph.IsIsolated`, `Digraph.isIsolated_iff`, `Digraph.isIsolated_iff_neighborSet_eq_empty`,
  `Digraph.IsIsolated.toSimpleGraphInclusive`, `Digraph.isIsolated_iff_toSimpleGraphInclusive`,
  `SimpleGraph.isIsolated_toDigraph_iff`, `Digraph.IsIsolated.sameNeighbor`,
  `Digraph.IsIsolated.sameNeighbor_iff`, `Digraph.isIsolated_reverse_iff`,
  `Digraph.Iso.isIsolated_iff`, `Digraph.quotient`, `Digraph.quotientHom`,
  `Digraph.toSimpleGraphInclusive_quotient`, `Digraph.quotient_adj_iff_nonempty_pushQuiver`,
  `Digraph.quotientToPushPrefunctor`, `Digraph.pushToQuotientPrefunctor`,
  `Digraph.quotientLiftHom_toPrefunctor_eq`, `Digraph.quotientSetoid`,
  `Digraph.quotientSetoidHom`, `Digraph.toSimpleGraphInclusive_quotientSetoid`
- `Digraph.orbitQuotient`, `Digraph.orbitQuotientBotIso`, `Digraph.orbitQuotientActHom`,
  `Digraph.orbitQuotientHomOfLe`, `Digraph.orbitQuotientCoherenceIso`,
  `Digraph.orbitQuotientOrbitQuotientIso`, `Digraph.sameNeighborSetoid`, `Digraph.TwinClass`,
  `Digraph.toTwinClass`, `Digraph.TwinClass.carrier`, `Digraph.twinQuotient`,
  `Digraph.twinQuotient_adj_mk`, `Digraph.isTwinFree_twinQuotient`,
  `Digraph.isLoopless_twinQuotient_iff`, `Digraph.isIsolated_twinQuotient_mk_iff`,
  `Digraph.eq_of_isIsolated_twinQuotient`
- `Digraph.twinClassPerm`, `Digraph.twinClassAut`, `Digraph.twinClassAutEquiv`,
  `Digraph.twinAutSubgroup`, `Digraph.normal_twinAutSubgroup`, `Digraph.twinAutSubgroupEquiv`,
  `Digraph.iSupIndep_twinClassAut`, `Digraph.twinAutSubgroup_eq_iSup`,
  `Digraph.orbitQuotientTwinAutIso`, `Digraph.twinQuotientIsoHom`, `Digraph.twinQuotientActHom`,
  `Digraph.injective_twinQuotientActHom`, `Digraph.sameNeighbor_of_isTransitive_fix_compl`,
  `Digraph.disjointSuppPiEquiv`,
  `Digraph.twinClass_bot_fin_two_unique`, `Digraph.exists_fin_two_twinQuotient_iso_self`,
  `Digraph.exists_fin_three_nontrivial_twinAutSubgroup`,
  `Digraph.exists_fin_four_not_injective_orbitQuotientActHom`
-/

@[expose] public section
open Function Relation
namespace Digraph
/-! ### 1. Isolated Vertices -/
section Isolated
variable {V W : Type*}

/-- A vertex `v` in a digraph `D` is isolated if it has neither outgoing nor incoming arcs. -/
def IsIsolated (D : Digraph V) (v : V) : Prop := (∀ w : V, ¬ D.Adj v w) ∧ (∀ u : V, ¬ D.Adj u v)

lemma isIsolated_def (D : Digraph V) (v : V) :
    D.IsIsolated v = ((∀ w : V, ¬ D.Adj v w) ∧ (∀ u : V, ¬ D.Adj u v)) := rfl

@[simp, grind =] theorem isIsolated_iff {D : Digraph V} {v : V} :
    D.IsIsolated v ↔ (∀ w : V, ¬ D.Adj v w) ∧ (∀ u : V, ¬ D.Adj u v) := .rfl

theorem IsIsolated.not_adj_left {D : Digraph V} {v : V} (h : D.IsIsolated v) (w : V) :
    ¬ D.Adj v w := h.1 w

theorem IsIsolated.not_adj_right {D : Digraph V} {v : V} (h : D.IsIsolated v) (u : V) :
    ¬ D.Adj u v := h.2 u

theorem IsIsolated.outNeighborSet_eq_empty {D : Digraph V} {v : V} (h : D.IsIsolated v) :
    D.outNeighborSet v = ∅ := Set.eq_empty_iff_forall_notMem.mpr h.1

theorem IsIsolated.inNeighborSet_eq_empty {D : Digraph V} {v : V} (h : D.IsIsolated v) :
    D.inNeighborSet v = ∅ := Set.eq_empty_iff_forall_notMem.mpr h.2

/-- A vertex is isolated iff both its out-neighborhood and in-neighborhood are empty. -/
theorem isIsolated_iff_neighborSet_eq_empty {D : Digraph V} {v : V} :
    D.IsIsolated v ↔ D.outNeighborSet v = ∅ ∧ D.inNeighborSet v = ∅ := by
  simp only [isIsolated_iff, Set.eq_empty_iff_forall_notMem, mem_outNeighborSet_iff,
    mem_inNeighborSet_iff]

/-- An isolated vertex of `D` is isolated in the inclusive underlying simple graph
`D.toSimpleGraphInclusive`. -/
theorem IsIsolated.toSimpleGraphInclusive {D : Digraph V} {v : V} (h : D.IsIsolated v) :
    D.toSimpleGraphInclusive.IsIsolated v := by
  intro w hw
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hw
  exact hw.2.elim (h.1 w) (h.2 w)

/-- A vertex `v` is isolated in `D` if and only if it is isolated in `D.toSimpleGraphInclusive`
and carries no self-loop `(v, v)`. -/
theorem isIsolated_iff_toSimpleGraphInclusive {D : Digraph V} {v : V} :
    D.IsIsolated v ↔ D.toSimpleGraphInclusive.IsIsolated v ∧ ¬ D.Adj v v := by
  refine ⟨fun h ↦ ⟨h.toSimpleGraphInclusive, h.1 v⟩, fun ⟨hiso, hloop⟩ ↦ ⟨fun w hvw ↦ ?_, ?_⟩⟩
  · by_cases hne : v = w
    · subst hne; exact hloop hvw
    · exact hiso w ⟨hne, .inl hvw⟩
  · intro u huv
    by_cases hne : v = u
    · subst hne; exact hloop huv
    · exact hiso u ⟨hne, .inr huv⟩

theorem isIsolated_bot (v : V) : (⊥ : Digraph V).IsIsolated v := by simp

/-- Any two isolated vertices in `D` are twins (neighborhood equivalent). -/
theorem IsIsolated.sameNeighbor {D : Digraph V} {u v : V}
    (hu : D.IsIsolated u) (hv : D.IsIsolated v) : D.SameNeighbor u v := by
  rw [Digraph.sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
  exact ⟨fun w ↦ iff_of_false (hu.1 w) (hv.1 w), fun w ↦ iff_of_false (hu.2 w) (hv.2 w)⟩

/-- A twin of an isolated vertex is itself isolated, and conversely. -/
theorem IsIsolated.sameNeighbor_iff {D : Digraph V} {u v : V} (hu : D.IsIsolated u) :
    D.SameNeighbor u v ↔ D.IsIsolated v :=
  ⟨fun huv ↦ ⟨fun w ↦ (sameOutNeighbor_iff.mp huv.sameOutNeighbor w).not.mp (hu.1 w),
      fun w ↦ (sameInNeighbor_iff.mp huv.sameInNeighbor w).not.mp (hu.2 w)⟩,
    fun hv ↦ hu.sameNeighbor hv⟩

/-- Arc reversal preserves and reflects vertex isolation. -/
theorem isIsolated_reverse_iff {D : Digraph V} {v : V} :
    D.reverse.IsIsolated v ↔ D.IsIsolated v := by simp only [isIsolated_iff, reverse_adj, and_comm]

/-- Digraph isomorphisms preserve and reflect vertex isolation. -/
theorem Iso.isIsolated_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {v : V} :
    E.IsIsolated (φ v) ↔ D.IsIsolated v := by
  rw [Digraph.isIsolated_iff, Digraph.isIsolated_iff, φ.surjective.forall, φ.surjective.forall]
  simp_rw [φ.map_rel_iff]

end Isolated
end Digraph

namespace SimpleGraph

/-- A vertex `v` is isolated in the bidirected digraph `G.toDigraph` if and only if `v` is
isolated in `G`. -/
theorem isIsolated_toDigraph_iff {V : Type*} {G : SimpleGraph V} {v : V} :
    G.toDigraph.IsIsolated v ↔ G.IsIsolated v := by
  simp only [Digraph.isIsolated_iff, toDigraph_adj, SimpleGraph.IsIsolated]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun u hu ↦ h u hu.symm⟩⟩

end SimpleGraph

namespace Digraph
/-! ### 2. General Relation and Setoid Quotients -/
section Quotients
variable {V W : Type*}

/-- Quotient digraph `D.quotient r` on `Quot r`. -/
def quotient (D : Digraph V) (r : V → V → Prop) : Digraph (Quot r) where
  Adj a b := ∃ u v : V, Quot.mk r u = a ∧ Quot.mk r v = b ∧ D.Adj u v

lemma quotient_def (D : Digraph V) (r : V → V → Prop) :
    D.quotient r = ⟨fun a b ↦ ∃ u v : V, Quot.mk r u = a ∧ Quot.mk r v = b ∧ D.Adj u v⟩ := rfl

@[simp, grind =] theorem quotient_adj {D : Digraph V} {r : V → V → Prop} {a b : Quot r} :
    (D.quotient r).Adj a b ↔ ∃ u v : V, Quot.mk r u = a ∧ Quot.mk r v = b ∧ D.Adj u v := .rfl

/-- Adjacency between `Quot.mk r x` and `Quot.mk r y` in `D.quotient r` via `EqvGen r`. -/
theorem quotient_adj_mk {D : Digraph V} {r : V → V → Prop} {x y : V} :
    (D.quotient r).Adj (Quot.mk r x) (Quot.mk r y) ↔
      ∃ u v : V, EqvGen r u x ∧ EqvGen r v y ∧ D.Adj u v := by simp only [quotient_adj, Quot.eq]

theorem quotient_adj_of_adj {D : Digraph V} {r : V → V → Prop} {u v : V} (h : D.Adj u v) :
    (D.quotient r).Adj (Quot.mk r u) (Quot.mk r v) := ⟨u, v, rfl, rfl, h⟩

/-- Canonical surjective digraph homomorphism `Quot.mk r : D → D.quotient r`. -/
def quotientHom (D : Digraph V) (r : V → V → Prop) : D.Hom (D.quotient r) :=
  ⟨Quot.mk r, quotient_adj_of_adj⟩

lemma quotientHom_def (D : Digraph V) (r : V → V → Prop) :
    (D.quotientHom r : V → Quot r) = Quot.mk r := rfl

@[simp, grind =] theorem quotientHom_apply (D : Digraph V) (r : V → V → Prop) (v : V) :
    D.quotientHom r v = Quot.mk r v := rfl

theorem quotientHom_surjective (D : Digraph V) (r : V → V → Prop) : Surjective (D.quotientHom r) :=
  Quot.exists_rep

@[simp] theorem quotient_bot (r : V → V → Prop) : (⊥ : Digraph V).quotient r = ⊥ := by
  ext a b; simp [quotient_adj]

/-- Quotienting commutes with arc reversal. -/
theorem quotient_reverse (D : Digraph V) (r : V → V → Prop) :
    (D.quotient r).reverse = D.reverse.quotient r := by
  ext a b; rw [reverse_adj, quotient_adj, quotient_adj]
  exact ⟨fun ⟨u, v, hu, hv, hadj⟩ ↦ ⟨v, u, hv, hu, reverse_adj.mpr hadj⟩,
    fun ⟨v, u, hv, hu, hadj⟩ ↦ ⟨u, v, hu, hv, reverse_adj.mp hadj⟩⟩

/-- Universal property of `Digraph.quotient`: `r`-invariant homomorphisms factor through it. -/
def quotientLiftHom {D : Digraph V} {E : Digraph W} {r : V → V → Prop}
    (φ : D.Hom E) (hφ : ∀ ⦃u v : V⦄, r u v → φ u = φ v) : (D.quotient r).Hom E :=
  ⟨Quot.lift φ hφ, by rintro a b ⟨u, v, rfl, rfl, huv⟩; exact φ.map_rel huv⟩

@[simp] theorem quotientLiftHom_mk {D : Digraph V} {E : Digraph W} {r : V → V → Prop}
    (φ : D.Hom E) (hφ : ∀ ⦃u v : V⦄, r u v → φ u = φ v) (v : V) :
    quotientLiftHom φ hφ (Quot.mk r v) = φ v := rfl

/-- Taking the inclusive underlying simple graph commutes with relation quotienting via
`SimpleGraph.map (Quot.mk r)`. -/
@[simp] theorem toSimpleGraphInclusive_quotient (D : Digraph V) (r : V → V → Prop) :
    (D.quotient r).toSimpleGraphInclusive = D.toSimpleGraphInclusive.map (Quot.mk r) := by
  ext a b
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, quotient_adj,
    SimpleGraph.map_adj', ne_eq]
  constructor
  · rintro ⟨hne, ⟨u, v, rfl, rfl, huv⟩ | ⟨v, u, rfl, rfl, hvu⟩⟩
    · exact ⟨hne, u, v, ⟨fun h ↦ hne (congrArg _ h), .inl huv⟩, rfl, rfl⟩
    · exact ⟨hne, u, v, ⟨fun h ↦ hne (congrArg _ h), .inr hvu⟩, rfl, rfl⟩
  · rintro ⟨hne, u, v, ⟨_, huv | hvu⟩, rfl, rfl⟩
    · exact ⟨hne, .inl ⟨u, v, rfl, rfl, huv⟩⟩
    · exact ⟨hne, .inr ⟨v, u, rfl, rfl, hvu⟩⟩

/-- Adjacency in `D.quotient r` holds if and only if the pushforward quiver along `Quot.mk r`
contains an arrow from `a` to `b`. -/
theorem quotient_adj_iff_nonempty_pushQuiver (D : Digraph V) (r : V → V → Prop) {a b : Quot r} :
    (D.quotient r).Adj a b ↔
      Nonempty (@Quiver.PushQuiver V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r) a b) := by
  constructor
  · rintro ⟨u, v, rfl, rfl, huv⟩
    exact ⟨@Quiver.PushQuiver.arrow V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r) u v ⟨huv⟩⟩
  · rintro ⟨h⟩
    cases h with
    | arrow e => exact ⟨_, _, rfl, rfl, e.down⟩

/-- Canonical prefunctor from `D.quotient r` to the pushforward quiver `Quiver.Push (Quot.mk r)`
(identity on vertices, choosing representing arcs on edges). -/
noncomputable def quotientToPushPrefunctor (D : Digraph V) (r : V → V → Prop) :
    @Prefunctor (Quot r) ⟨(D.quotient r).AdjHom⟩
      (Quiver.Push (Quot.mk r)) (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r)) :=
  @Prefunctor.mk (Quot r) ⟨(D.quotient r).AdjHom⟩
    (Quiver.Push (Quot.mk r)) (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r))
    (fun a : Quot r ↦ (a : Quiver.Push (Quot.mk r)))
    (fun {a b} e ↦ by
      rcases e with ⟨h⟩
      have hu := Classical.choose_spec h
      have hv := Classical.choose_spec hu
      let f : @Quiver.Hom (Quiver.Push (Quot.mk r))
          (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r))
          (Quot.mk r (Classical.choose h)) (Quot.mk r (Classical.choose hu)) :=
        @Quiver.PushQuiver.arrow V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r)
          (Classical.choose h) (Classical.choose hu) ⟨hv.2.2⟩
      exact Eq.mp (congrArg₂ (@Quiver.Hom (Quiver.Push (Quot.mk r))
        (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r))) hv.1 hv.2.1) f)

@[simp] theorem quotientToPushPrefunctor_obj (D : Digraph V) (r : V → V → Prop) (a : Quot r) :
    @Prefunctor.obj (Quot r) ⟨(D.quotient r).AdjHom⟩
      (Quiver.Push (Quot.mk r)) (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r))
      (D.quotientToPushPrefunctor r) a = a := rfl

/-- Canonical prefunctor from the pushforward quiver `Quiver.Push (Quot.mk r)` to `D.quotient r`
(identity on vertices, projecting pushed arrows to quotient arcs). -/
def pushToQuotientPrefunctor (D : Digraph V) (r : V → V → Prop) :
    @Prefunctor (Quiver.Push (Quot.mk r)) (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r))
      (Quot r) ⟨(D.quotient r).AdjHom⟩ :=
  @Prefunctor.mk (Quiver.Push (Quot.mk r)) (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r))
    (Quot r) ⟨(D.quotient r).AdjHom⟩
    (fun a : Quiver.Push (Quot.mk r) ↦ (a : Quot r))
    (fun {a b} f ↦ by
      cases f with
      | arrow e => exact ⟨⟨_, _, rfl, rfl, e.down⟩⟩)

@[simp] theorem pushToQuotientPrefunctor_obj (D : Digraph V) (r : V → V → Prop)
    (a : Quiver.Push (Quot.mk r)) :
    @Prefunctor.obj (Quiver.Push (Quot.mk r))
      (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r))
      (Quot r) ⟨(D.quotient r).AdjHom⟩
      (D.pushToQuotientPrefunctor r) a = a := rfl

/-- Composing `Quiver.Push.of (Quot.mk r)` with `D.pushToQuotientPrefunctor r` recovers
`(D.quotientHom r).toPrefunctor`. -/
theorem pushOf_comp_pushToQuotientPrefunctor (D : Digraph V) (r : V → V → Prop) :
    @Prefunctor.comp V ⟨D.AdjHom⟩
      (Quiver.Push (Quot.mk r)) (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r))
      (Quot r) ⟨(D.quotient r).AdjHom⟩
      (@Quiver.Push.of V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r))
      (D.pushToQuotientPrefunctor r) = (D.quotientHom r).toPrefunctor := rfl

/-- Round-tripping from `D.quotient r` through `Quiver.Push (Quot.mk r)` and back recovers the
identity prefunctor on `D.quotient r`. -/
theorem quotientToPushPrefunctor_comp_pushToQuotientPrefunctor (D : Digraph V) (r : V → V → Prop) :
    @Prefunctor.comp (Quot r) ⟨(D.quotient r).AdjHom⟩
      (Quiver.Push (Quot.mk r)) (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r))
      (Quot r) ⟨(D.quotient r).AdjHom⟩
      (D.quotientToPushPrefunctor r)
      (D.pushToQuotientPrefunctor r) =
      @Prefunctor.id (Quot r) ⟨(D.quotient r).AdjHom⟩ :=
  @Prefunctor.ext (Quot r) ⟨(D.quotient r).AdjHom⟩ (Quot r) ⟨(D.quotient r).AdjHom⟩ _ _
    (fun _ ↦ rfl) (fun _ _ f ↦ by cases f; rfl)

/-- Universal lifting through `D.quotientLiftHom` factors through `Quiver.Push.lift (Quot.mk r)`
via `D.quotientToPushPrefunctor r`. -/
theorem quotientLiftHom_toPrefunctor_eq {D : Digraph V} {E : Digraph W} {r : V → V → Prop}
    (φ : D.Hom E) (hφ : ∀ ⦃u v : V⦄, r u v → φ u = φ v) :
    (D.quotientLiftHom φ hφ).toPrefunctor =
      @Prefunctor.comp (Quot r) ⟨(D.quotient r).AdjHom⟩
        (Quiver.Push (Quot.mk r)) (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r))
        W ⟨E.AdjHom⟩
        (D.quotientToPushPrefunctor r)
        (@Quiver.Push.lift V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r) W ⟨E.AdjHom⟩
          φ.toPrefunctor (Quot.lift φ hφ) fun _ ↦ rfl) :=
  @Prefunctor.ext (Quot r) ⟨(D.quotient r).AdjHom⟩ W ⟨E.AdjHom⟩ _ _
    (fun _ ↦ rfl) (fun _ _ f ↦ by cases f; rfl)

/-- Pulling `D.quotientLiftHom` back along `D.pushToQuotientPrefunctor r` coincides with
`Quiver.Push.lift (Quot.mk r)`. -/
theorem pushToQuotientPrefunctor_comp_quotientLiftHom_toPrefunctor
    {D : Digraph V} {E : Digraph W} {r : V → V → Prop}
    (φ : D.Hom E) (hφ : ∀ ⦃u v : V⦄, r u v → φ u = φ v) :
    @Prefunctor.comp (Quiver.Push (Quot.mk r))
      (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r))
      (Quot r) ⟨(D.quotient r).AdjHom⟩
      W ⟨E.AdjHom⟩
      (D.pushToQuotientPrefunctor r)
      (D.quotientLiftHom φ hφ).toPrefunctor =
    @Quiver.Push.lift V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r) W ⟨E.AdjHom⟩
      φ.toPrefunctor (Quot.lift φ hφ) fun _ ↦ rfl :=
  @Prefunctor.ext (Quiver.Push (Quot.mk r))
    (@Quiver.instPush V ⟨D.AdjHom⟩ (Quot r) (Quot.mk r)) W ⟨E.AdjHom⟩ _ _
    (fun _ ↦ rfl) (fun _ _ f ↦ by cases f; rfl)

/-- Quotient digraph `D.quotientSetoid s` on `Quotient s` for a setoid `s : Setoid V`. -/
def quotientSetoid (D : Digraph V) (s : Setoid V) : Digraph (Quotient s) := D.quotient s.r

lemma quotientSetoid_def (D : Digraph V) (s : Setoid V) : D.quotientSetoid s = D.quotient s.r := rfl

@[simp, grind =] theorem quotientSetoid_adj {D : Digraph V} {s : Setoid V} {a b : Quotient s} :
    (D.quotientSetoid s).Adj a b ↔ ∃ u v : V, ⟦u⟧ = a ∧ ⟦v⟧ = b ∧ D.Adj u v := .rfl

/-- Adjacency between quotient classes `⟦x⟧` and `⟦y⟧` in `D.quotientSetoid s`. -/
theorem quotientSetoid_adj_mk {D : Digraph V} {s : Setoid V} {x y : V} :
    (D.quotientSetoid s).Adj ⟦x⟧ ⟦y⟧ ↔ ∃ u v : V, s.r u x ∧ s.r v y ∧ D.Adj u v := by
  simp only [quotientSetoid_adj, Quotient.eq]

theorem quotientSetoid_adj_of_adj {D : Digraph V} {s : Setoid V} {u v : V} (h : D.Adj u v) :
    (D.quotientSetoid s).Adj ⟦u⟧ ⟦v⟧ := ⟨u, v, rfl, rfl, h⟩

/-- Canonical surjective digraph homomorphism `Quotient.mk s : D → D.quotientSetoid s`. -/
def quotientSetoidHom (D : Digraph V) (s : Setoid V) : D.Hom (D.quotientSetoid s) :=
  D.quotientHom s.r

lemma quotientSetoidHom_def (D : Digraph V) (s : Setoid V) :
    (D.quotientSetoidHom s : V → Quotient s) = Quotient.mk s := rfl

@[simp, grind =] theorem quotientSetoidHom_apply (D : Digraph V) (s : Setoid V) (v : V) :
    D.quotientSetoidHom s v = ⟦v⟧ := rfl

theorem quotientSetoidHom_surjective (D : Digraph V) (s : Setoid V) :
    Surjective (D.quotientSetoidHom s) := Quotient.mk_surjective

@[simp] theorem quotientSetoid_bot (s : Setoid V) : (⊥ : Digraph V).quotientSetoid s = ⊥ :=
  quotient_bot s.r

/-- Setoid quotienting commutes with arc reversal. -/
theorem quotientSetoid_reverse (D : Digraph V) (s : Setoid V) :
    (D.quotientSetoid s).reverse = D.reverse.quotientSetoid s := D.quotient_reverse s.r

/-- Universal property of `Digraph.quotientSetoid`: `s`-invariant morphisms factor through it. -/
def quotientSetoidLiftHom {D : Digraph V} {E : Digraph W} {s : Setoid V}
    (φ : D.Hom E) (hφ : ∀ ⦃u v : V⦄, s.r u v → φ u = φ v) : (D.quotientSetoid s).Hom E :=
  quotientLiftHom φ hφ

@[simp] theorem quotientSetoidLiftHom_mk {D : Digraph V} {E : Digraph W} {s : Setoid V}
    (φ : D.Hom E) (hφ : ∀ ⦃u v : V⦄, s.r u v → φ u = φ v) (v : V) :
    quotientSetoidLiftHom φ hφ ⟦v⟧ = φ v := rfl

/-- Taking the inclusive underlying simple graph commutes with setoid quotienting via
`SimpleGraph.map (Quotient.mk s)`. -/
@[simp] theorem toSimpleGraphInclusive_quotientSetoid (D : Digraph V) (s : Setoid V) :
    (D.quotientSetoid s).toSimpleGraphInclusive = D.toSimpleGraphInclusive.map (Quotient.mk s) :=
  D.toSimpleGraphInclusive_quotient s.r
end Quotients
/-! ### 3. Automorphism-Orbit Quotients and Inherited Actions -/
section OrbitQuotient
variable {V : Type*}

/-- The orbit quotient digraph `D.orbitQuotient Γ` of `D` by an automorphism subgroup `Γ`. -/
def orbitQuotient (D : Digraph V) (Γ : Subgroup (D.Iso D)) :
    Digraph (MulAction.orbitRel.Quotient Γ V) := D.quotientSetoid (MulAction.orbitRel Γ V)

lemma orbitQuotient_def (D : Digraph V) (Γ : Subgroup (D.Iso D)) :
    D.orbitQuotient Γ = D.quotientSetoid (MulAction.orbitRel Γ V) := rfl

@[grind =] theorem orbitQuotient_adj {D : Digraph V} {Γ : Subgroup (D.Iso D)}
    {a b : MulAction.orbitRel.Quotient Γ V} :
    (D.orbitQuotient Γ).Adj a b ↔ ∃ u v : V, ⟦u⟧ = a ∧ ⟦v⟧ = b ∧ D.Adj u v := .rfl

/-- Orbit-witness characterization of adjacency in `D.orbitQuotient Γ` between `⟦u⟧` and `⟦v⟧`. -/
theorem orbitQuotient_mk_adj_iff {D : Digraph V} {Γ : Subgroup (D.Iso D)} {u v : V} :
    (D.orbitQuotient Γ).Adj ⟦u⟧ ⟦v⟧ ↔
      ∃ u' ∈ MulAction.orbit Γ u, ∃ v' ∈ MulAction.orbit Γ v, D.Adj u' v' := by
  rw [orbitQuotient_def, quotientSetoid_adj_mk]
  exact ⟨fun ⟨u', v', hu, hv, h⟩ ↦ ⟨u', hu, v', hv, h⟩,
    fun ⟨u', hu, v', hv, h⟩ ↦ ⟨u', v', hu, hv, h⟩⟩

/-- Single-automorphism characterization of adjacency in `D.orbitQuotient Γ`. -/
theorem orbitQuotient_adj_mk {D : Digraph V} {Γ : Subgroup (D.Iso D)} {u v : V} :
    (D.orbitQuotient Γ).Adj ⟦u⟧ ⟦v⟧ ↔ ∃ γ : Γ, D.Adj u (γ • v) := by
  rw [orbitQuotient_mk_adj_iff]; constructor
  · rintro ⟨u', ⟨γ₁, rfl⟩, v', ⟨γ₂, rfl⟩, hadj⟩
    exact ⟨γ₁⁻¹ * γ₂, by simpa [Subgroup.smul_def, mul_smul] using (γ₁⁻¹).1.map_rel_iff.mpr hadj⟩
  · rintro ⟨γ, hadj⟩; exact ⟨u, MulAction.mem_orbit_self u, γ • v, MulAction.mem_orbit v γ, hadj⟩

/-- Symmetric single-automorphism characterization of adjacency in `D.orbitQuotient Γ`. -/
theorem orbitQuotient_adj_mk_left {D : Digraph V} {Γ : Subgroup (D.Iso D)} {u v : V} :
    (D.orbitQuotient Γ).Adj ⟦u⟧ ⟦v⟧ ↔ ∃ γ : Γ, D.Adj (γ • u) v := by
  rw [orbitQuotient_adj_mk]
  exact ⟨fun ⟨γ, hadj⟩ ↦ ⟨γ⁻¹, by simpa [Subgroup.smul_def] using (γ⁻¹).1.map_rel_iff.mpr hadj⟩,
    fun ⟨γ, hadj⟩ ↦ ⟨γ⁻¹, by simpa [Subgroup.smul_def] using (γ⁻¹).1.map_rel_iff.mpr hadj⟩⟩

/-- Canonical surjective digraph homomorphism `D → D.orbitQuotient Γ`. -/
def orbitQuotientHom (D : Digraph V) (Γ : Subgroup (D.Iso D)) : D.Hom (D.orbitQuotient Γ) :=
  D.quotientSetoidHom (MulAction.orbitRel Γ V)

@[simp, grind =] theorem orbitQuotientHom_apply (D : Digraph V) (Γ : Subgroup (D.Iso D)) (v : V) :
    D.orbitQuotientHom Γ v = ⟦v⟧ := rfl

/-- Quotienting `D` by the trivial subgroup `⊥` recovers a digraph isomorphic to `D`. -/
def orbitQuotientBotIso (D : Digraph V) : (D.orbitQuotient ⊥).Iso D where
  toFun := Quotient.lift id fun _ _ ⟨⟨γ, hγ⟩, h⟩ ↦ by
    obtain rfl : γ = 1 := Subgroup.mem_bot.mp hγ; simpa [Subgroup.smul_def] using h.symm
  invFun v := ⟦v⟧
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv _ := rfl
  map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂' a b fun u v ↦ by
    change D.Adj u v ↔ (D.orbitQuotient ⊥).Adj ⟦u⟧ ⟦v⟧; rw [orbitQuotient_adj_mk]
    exact ⟨fun hadj ↦ ⟨1, by simpa using hadj⟩,
      fun ⟨⟨γ, hγ⟩, hadj⟩ ↦ by simpa [Subgroup.mem_bot.mp hγ] using hadj⟩

@[simp] theorem orbitQuotientBotIso_apply (D : Digraph V) (v : V) :
    D.orbitQuotientBotIso ⟦v⟧ = v := rfl

@[simp] theorem orbitQuotientBotIso_symm_apply (D : Digraph V) (v : V) :
    D.orbitQuotientBotIso.symm v = ⟦v⟧ := rfl

/-- Subgroup inclusion `Γ ≤ Δ` induces a coarsening homomorphism `D.orbitQuotient Γ →
D.orbitQuotient Δ`. -/
def orbitQuotientHomOfLe (D : Digraph V) {Γ Δ : Subgroup (D.Iso D)} (hΓΔ : Γ ≤ Δ) :
    (D.orbitQuotient Γ).Hom (D.orbitQuotient Δ) where
  toFun := Quotient.map' id fun _ _ h ↦ by rcases h with ⟨γ, rfl⟩; exact ⟨⟨γ.1, hΓΔ γ.2⟩, rfl⟩
  map_rel' := by rintro a b ⟨u, v, rfl, rfl, huv⟩; exact quotientSetoid_adj_of_adj huv

@[simp] theorem orbitQuotientHomOfLe_mk (D : Digraph V) {Γ Δ : Subgroup (D.Iso D)} (hΓΔ : Γ ≤ Δ)
    (v : V) : D.orbitQuotientHomOfLe hΓΔ ⟦v⟧ = ⟦v⟧ := rfl

/-- The coarsening homomorphism `Digraph.orbitQuotientHomOfLe` is surjective. -/
theorem surjective_orbitQuotientHomOfLe (D : Digraph V) {Γ Δ : Subgroup (D.Iso D)} (hΓΔ : Γ ≤ Δ) :
    Surjective (D.orbitQuotientHomOfLe hΓΔ) :=
  fun q ↦ Quotient.inductionOn' q fun v ↦ ⟨⟦v⟧, rfl⟩

/-- General coarsening coherence: for `Γ ≤ Δ`, the quotient of `D.orbitQuotient Γ` by the kernel
equivalence of `D.orbitQuotientHomOfLe hΓΔ` is isomorphic to `D.orbitQuotient Δ`. -/
def orbitQuotientCoherenceIso (D : Digraph V) {Γ Δ : Subgroup (D.Iso D)} (hΓΔ : Γ ≤ Δ) :
    ((D.orbitQuotient Γ).quotientSetoid
      (Setoid.ker (D.orbitQuotientHomOfLe hΓΔ))).Iso (D.orbitQuotient Δ) where
  toFun := Quotient.lift (D.orbitQuotientHomOfLe hΓΔ) fun _ _ h ↦ h
  invFun := Quotient.lift (fun v : V ↦ ⟦(⟦v⟧ : MulAction.orbitRel.Quotient Γ V)⟧) fun u v h ↦
    Quotient.sound (show D.orbitQuotientHomOfLe hΓΔ ⟦u⟧ = D.orbitQuotientHomOfLe hΓΔ ⟦v⟧ from
      Quotient.sound h)
  left_inv q := Quotient.inductionOn' q fun a ↦ Quotient.inductionOn' a fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  map_rel_iff' := fun {q₁ q₂} ↦ Quotient.inductionOn₂' q₁ q₂ fun a b ↦
    Quotient.inductionOn₂' a b fun u v ↦ by
      change (D.orbitQuotient Δ).Adj ⟦u⟧ ⟦v⟧ ↔
        ((D.orbitQuotient Γ).quotientSetoid (Setoid.ker (D.orbitQuotientHomOfLe hΓΔ))).Adj
          ⟦⟦u⟧⟧ ⟦⟦v⟧⟧
      rw [quotientSetoid_adj_mk]; constructor
      · intro hadj; rw [orbitQuotient_mk_adj_iff] at hadj
        rcases hadj with ⟨u', hu', v', hv', hrel⟩
        exact ⟨⟦u'⟧, ⟦v'⟧, Quotient.sound hu', Quotient.sound hv', quotientSetoid_adj_of_adj hrel⟩
      · rintro ⟨a', b', ha', hb', hadj⟩
        refine Quotient.inductionOn₂' a' b' (fun u' v' ha' hb' hadj ↦ ?_) ha' hb' hadj
        rw [orbitQuotient_mk_adj_iff] at hadj ⊢
        rcases hadj with ⟨u'', ⟨γ₁, rfl⟩, v'', ⟨γ₂, rfl⟩, hrel⟩
        exact ⟨γ₁ • u', MulAction.mem_orbit_trans ⟨⟨γ₁.1, hΓΔ γ₁.2⟩, rfl⟩ (Quotient.exact ha'),
          γ₂ • v', MulAction.mem_orbit_trans ⟨⟨γ₂.1, hΓΔ γ₂.2⟩, rfl⟩ (Quotient.exact hb'), hrel⟩

@[simp] theorem orbitQuotientCoherenceIso_mk (D : Digraph V) {Γ Δ : Subgroup (D.Iso D)}
    (hΓΔ : Γ ≤ Δ) (v : V) :
    D.orbitQuotientCoherenceIso hΓΔ ⟦(⟦v⟧ : MulAction.orbitRel.Quotient Γ V)⟧ = ⟦v⟧ := rfl

@[simp] theorem orbitQuotientCoherenceIso_symm_mk (D : Digraph V) {Γ Δ : Subgroup (D.Iso D)}
    (hΓΔ : Γ ≤ Δ) (v : V) :
    (D.orbitQuotientCoherenceIso hΓΔ).symm ⟦v⟧ =
      ⟦(⟦v⟧ : MulAction.orbitRel.Quotient Γ V)⟧ := rfl

/-- Inherited quotient action homomorphism: for `N ≤ G` with `N.subgroupOf G` normal in `G`,
`G ⧸ N.subgroupOf G` acts by digraph automorphisms on `D.orbitQuotient N`. -/
def orbitQuotientActHom (D : Digraph V) {N G : Subgroup (D.Iso D)} (hNG : N ≤ G)
    [(N.subgroupOf G).Normal] :
    (G ⧸ N.subgroupOf G) →* ((D.orbitQuotient N).Iso (D.orbitQuotient N)) := by
  have hnorm := (Subgroup.normal_subgroupOf_iff hNG).mp inferInstance
  refine QuotientGroup.lift (N.subgroupOf G)
    { toFun := fun g ↦
        { toFun := Quotient.map' (g.1 • ·) fun u v ⟨n, hn⟩ ↦
            ⟨⟨g.1 * n.1 * g.1⁻¹, hnorm n.1 g.1 n.2 g.2⟩,
              by simp [Subgroup.smul_def, mul_smul, ← hn]⟩
          invFun := Quotient.map' (g.1⁻¹ • ·) fun u v ⟨n, hn⟩ ↦
            ⟨⟨g.1⁻¹ * n.1 * g.1, by simpa using hnorm n.1 g⁻¹.1 n.2 g⁻¹.2⟩,
              by simp [Subgroup.smul_def, mul_smul, ← hn]⟩
          left_inv q := Quotient.inductionOn' q fun v ↦
            congrArg (Quotient.mk (MulAction.orbitRel N V)) (inv_smul_smul g.1 v)
          right_inv q := Quotient.inductionOn' q fun v ↦
            congrArg (Quotient.mk (MulAction.orbitRel N V)) (smul_inv_smul g.1 v)
          map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂' a b fun u v ↦ by
            change (D.orbitQuotient N).Adj ⟦g.1 • u⟧ ⟦g.1 • v⟧ ↔ (D.orbitQuotient N).Adj ⟦u⟧ ⟦v⟧
            rw [orbitQuotient_adj_mk, orbitQuotient_adj_mk]
            exact ⟨fun ⟨n, h⟩ ↦ ⟨⟨g.1⁻¹ * n.1 * g.1, by simpa using hnorm n.1 g⁻¹.1 n.2 g⁻¹.2⟩,
                by simpa [Subgroup.smul_def, mul_smul] using g.1⁻¹.map_rel_iff.mpr h⟩,
              fun ⟨n, h⟩ ↦ ⟨⟨g.1 * n.1 * g.1⁻¹, hnorm n.1 g.1 n.2 g.2⟩,
                by simpa [Subgroup.smul_def, mul_smul] using g.1.map_rel_iff.mpr h⟩⟩ }
      map_one' := RelIso.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
      map_mul' := fun _ _ ↦ RelIso.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl }
    (fun g hg ↦ RelIso.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
      change (⟦g.1 • x⟧ : MulAction.orbitRel.Quotient N V) = ⟦x⟧
      exact Quotient.sound ⟨⟨g.1, (Subgroup.mem_subgroupOf).mp hg⟩, rfl⟩)

@[simp] theorem orbitQuotientActHom_mk_apply (D : Digraph V) {N G : Subgroup (D.Iso D)}
    (hNG : N ≤ G) [(N.subgroupOf G).Normal] (g : G) (v : V) :
    D.orbitQuotientActHom hNG (g : G ⧸ N.subgroupOf G) ⟦v⟧ = ⟦(g : D.Iso D) v⟧ := rfl

/-- Orbit equivalence for `(G ⧸ N.subgroupOf G)` on `D.orbitQuotient N` equals `G`-orbits. -/
theorem orbitRel_orbitQuotientActHom_range {D : Digraph V} {N G : Subgroup (D.Iso D)}
    (hNG : N ≤ G) [(N.subgroupOf G).Normal] {u v : V} :
    MulAction.orbitRel (D.orbitQuotientActHom hNG).range (MulAction.orbitRel.Quotient N V)
      ⟦u⟧ ⟦v⟧ ↔ MulAction.orbitRel G V u v := by
  constructor
  · rintro ⟨⟨φ, gq, rfl⟩, hφ⟩; refine QuotientGroup.induction_on gq (fun g hφ ↦ ?_) hφ
    change D.orbitQuotientActHom hNG (g : G ⧸ N.subgroupOf G) ⟦v⟧ = ⟦u⟧ at hφ
    rw [orbitQuotientActHom_mk_apply, Quotient.eq] at hφ; rcases hφ with ⟨n, hn⟩
    refine ⟨⟨n.1⁻¹, hNG (N.inv_mem n.2)⟩ * g, ?_⟩
    simpa [Subgroup.smul_def, mul_smul] using congrArg (n.1⁻¹ • ·) hn.symm
  · rintro ⟨g, rfl⟩; refine ⟨⟨D.orbitQuotientActHom hNG (g : G ⧸ N.subgroupOf G), ⟨g, rfl⟩⟩, ?_⟩
    change D.orbitQuotientActHom hNG (g : G ⧸ N.subgroupOf G) ⟦v⟧ = ⟦g • v⟧
    rw [orbitQuotientActHom_mk_apply]; rfl

/-- Normal-tower coherence: quotienting `D.orbitQuotient N` by `(D.orbitQuotientActHom hNG).range`
is isomorphic to `D.orbitQuotient G`. -/
def orbitQuotientOrbitQuotientIso (D : Digraph V) {N G : Subgroup (D.Iso D)} (hNG : N ≤ G)
    [(N.subgroupOf G).Normal] :
    ((D.orbitQuotient N).orbitQuotient (D.orbitQuotientActHom hNG).range).Iso
      (D.orbitQuotient G) where
  toFun := Quotient.lift (Quotient.lift (fun v : V ↦ (⟦v⟧ : MulAction.orbitRel.Quotient G V))
    fun _ _ ⟨n, h⟩ ↦ Quotient.sound ⟨⟨n.1, hNG n.2⟩, h⟩) fun a b h ↦
      Quotient.inductionOn₂' a b (fun _ _ h ↦ Quotient.sound
        ((orbitRel_orbitQuotientActHom_range hNG).mp h)) h
  invFun := Quotient.lift (fun v : V ↦ ⟦(⟦v⟧ : MulAction.orbitRel.Quotient N V)⟧)
    fun _ _ h ↦ Quotient.sound ((orbitRel_orbitQuotientActHom_range hNG).mpr h)
  left_inv q := Quotient.inductionOn' q fun a ↦ Quotient.inductionOn' a fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  map_rel_iff' := fun {q₁ q₂} ↦ Quotient.inductionOn₂' q₁ q₂ fun a b ↦
    Quotient.inductionOn₂' a b fun u v ↦ by
      change (D.orbitQuotient G).Adj ⟦u⟧ ⟦v⟧ ↔
        ((D.orbitQuotient N).orbitQuotient (D.orbitQuotientActHom hNG).range).Adj ⟦⟦u⟧⟧ ⟦⟦v⟧⟧
      rw [orbitQuotient_mk_adj_iff, orbitQuotient_mk_adj_iff]; constructor
      · rintro ⟨u', hu', v', hv', hrel⟩
        exact ⟨⟦u'⟧, (orbitRel_orbitQuotientActHom_range hNG).mpr hu',
          ⟦v'⟧, (orbitRel_orbitQuotientActHom_range hNG).mpr hv', quotientSetoid_adj_of_adj hrel⟩
      · rintro ⟨a', ha', b', hb', hadj⟩
        refine Quotient.inductionOn₂' a' b' (fun u' v' ha' hb' hadj ↦ ?_) ha' hb' hadj
        rw [orbitQuotient_mk_adj_iff] at hadj; rcases hadj with ⟨u'', hu'', v'', hv'', hrel⟩
        have hG : ∀ {x y : V}, x ∈ MulAction.orbit N y → x ∈ MulAction.orbit G y :=
          fun {x y} hxy ↦ by rcases hxy with ⟨n, rfl⟩; exact ⟨⟨n.1, hNG n.2⟩, rfl⟩
        exact ⟨u'', MulAction.mem_orbit_trans (hG hu'')
            ((orbitRel_orbitQuotientActHom_range hNG).mp ha'),
          v'', MulAction.mem_orbit_trans (hG hv'')
            ((orbitRel_orbitQuotientActHom_range hNG).mp hb'), hrel⟩

@[simp] theorem orbitQuotientOrbitQuotientIso_mk (D : Digraph V) {N G : Subgroup (D.Iso D)}
    (hNG : N ≤ G) [(N.subgroupOf G).Normal] (v : V) :
    D.orbitQuotientOrbitQuotientIso hNG
      ⟦(⟦v⟧ : MulAction.orbitRel.Quotient N V)⟧ = ⟦v⟧ := rfl

@[simp] theorem orbitQuotientOrbitQuotientIso_symm_mk (D : Digraph V) {N G : Subgroup (D.Iso D)}
    (hNG : N ≤ G) [(N.subgroupOf G).Normal] (v : V) :
    (D.orbitQuotientOrbitQuotientIso hNG).symm ⟦v⟧ =
      ⟦(⟦v⟧ : MulAction.orbitRel.Quotient N V)⟧ := rfl

end OrbitQuotient

/-! ### 4. Classical Twin Quotient -/

section TwinQuotient
variable {V : Type*}

/-- The twin (neighborhood equivalence) relation on `V` packaged as a `Setoid V`. -/
def sameNeighborSetoid (D : Digraph V) : Setoid V := ⟨D.SameNeighbor, D.equivalence_sameNeighbor⟩

lemma sameNeighborSetoid_def (D : Digraph V) :
    D.sameNeighborSetoid = ⟨D.SameNeighbor, D.equivalence_sameNeighbor⟩ := rfl

@[simp] theorem sameNeighborSetoid_r {D : Digraph V} {u v : V} :
    D.sameNeighborSetoid.r u v ↔ D.SameNeighbor u v := .rfl

theorem sameNeighborSetoid_reverse (D : Digraph V) :
    D.reverse.sameNeighborSetoid = D.sameNeighborSetoid :=
  Setoid.ext fun _ _ ↦ sameNeighbor_reverse_iff

/-- The type of twin equivalence classes of vertices in `D`. -/
abbrev TwinClass (D : Digraph V) := Quotient D.sameNeighborSetoid

/-- Quotient map sending a vertex `v : V` to its twin equivalence class `⟦v⟧ : D.TwinClass`. -/
def toTwinClass (D : Digraph V) (v : V) : D.TwinClass := ⟦v⟧

lemma toTwinClass_def (D : Digraph V) (v : V) : D.toTwinClass v = ⟦v⟧ := rfl

theorem toTwinClass_surjective (D : Digraph V) : Surjective D.toTwinClass := Quotient.mk_surjective

@[simp, grind =] theorem toTwinClass_eq_iff {D : Digraph V} {u v : V} :
    D.toTwinClass u = D.toTwinClass v ↔ D.SameNeighbor u v := Quotient.eq

/-- The vertex set (carrier) of a twin equivalence class `C : D.TwinClass`. -/
def TwinClass.carrier {D : Digraph V} (C : D.TwinClass) : Set V := {v | D.toTwinClass v = C}

lemma TwinClass.carrier_def {D : Digraph V} (C : D.TwinClass) :
    C.carrier = {v | D.toTwinClass v = C} := rfl

@[simp, grind =] theorem TwinClass.mem_carrier {D : Digraph V} {C : D.TwinClass} {v : V} :
    v ∈ C.carrier ↔ D.toTwinClass v = C := .rfl

theorem TwinClass.mem_carrier_self (D : Digraph V) (v : V) : v ∈ (D.toTwinClass v).carrier := rfl

theorem TwinClass.mem_carrier_toTwinClass_iff {D : Digraph V} {u v : V} :
    u ∈ (D.toTwinClass v).carrier ↔ D.SameNeighbor u v := toTwinClass_eq_iff

theorem TwinClass.carrier_nonempty {D : Digraph V} (C : D.TwinClass) : C.carrier.Nonempty :=
  D.toTwinClass_surjective C

theorem TwinClass.carrier_injective (D : Digraph V) : Injective (TwinClass.carrier (D := D)) := by
  intro C₁ C₂ h; obtain ⟨v, hv⟩ := C₁.carrier_nonempty
  exact hv.symm.trans (by rw [← TwinClass.mem_carrier, ← h]; exact hv)

@[simp] theorem TwinClass.carrier_eq_iff {D : Digraph V} {C₁ C₂ : D.TwinClass} :
    C₁.carrier = C₂.carrier ↔ C₁ = C₂ := (TwinClass.carrier_injective D).eq_iff

theorem TwinClass.disjoint_carrier_of_ne {D : Digraph V} {C₁ C₂ : D.TwinClass} (hne : C₁ ≠ C₂) :
    Disjoint C₁.carrier C₂.carrier := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

theorem TwinClass.pairwise_disjoint_carrier (D : Digraph V) :
    Pairwise (fun C₁ C₂ : D.TwinClass ↦ Disjoint C₁.carrier C₂.carrier) :=
  fun _ _ hne ↦ TwinClass.disjoint_carrier_of_ne hne

theorem TwinClass.iUnion_carrier (D : Digraph V) : (⋃ C : D.TwinClass, C.carrier) = Set.univ := by
  ext v; simp only [Set.mem_iUnion, TwinClass.mem_carrier, Set.mem_univ, iff_true]
  exact ⟨D.toTwinClass v, rfl⟩

theorem TwinClass.sameNeighbor_of_mem_carrier {D : Digraph V} {C : D.TwinClass} {u v : V}
    (hu : u ∈ C.carrier) (hv : v ∈ C.carrier) : D.SameNeighbor u v :=
  toTwinClass_eq_iff.mp (hu.trans hv.symm)

/-- Canonical decomposition of `V` as the disjoint union of twin-class carriers. -/
def twinClassSigmaEquiv (D : Digraph V) : V ≃ Σ C : D.TwinClass, C.carrier where
  toFun v := ⟨D.toTwinClass v, v, rfl⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by rintro ⟨C, v, rfl⟩; rfl

/-- The classical twin quotient digraph `D.twinQuotient` on `D.TwinClass`. -/
def twinQuotient (D : Digraph V) : Digraph D.TwinClass := D.quotientSetoid D.sameNeighborSetoid

lemma twinQuotient_def (D : Digraph V) :
    D.twinQuotient = D.quotientSetoid D.sameNeighborSetoid := rfl

@[grind =] theorem twinQuotient_adj {D : Digraph V} {C₁ C₂ : D.TwinClass} :
    D.twinQuotient.Adj C₁ C₂ ↔ ∃ u v : V, ⟦u⟧ = C₁ ∧ ⟦v⟧ = C₂ ∧ D.Adj u v := .rfl

/-- Exactness of twin reduction: `⟦u⟧` is adjacent to `⟦v⟧` in `D.twinQuotient` iff
`D.Adj u v`. -/
@[simp, grind =] theorem twinQuotient_adj_mk {D : Digraph V} {u v : V} :
    D.twinQuotient.Adj ⟦u⟧ ⟦v⟧ ↔ D.Adj u v := by
  rw [twinQuotient_def, quotientSetoid_adj_mk]
  exact ⟨fun ⟨_, _, hu, hv, hadj⟩ ↦ (sameInNeighbor_iff.mp hv.sameInNeighbor u).mp
      ((sameOutNeighbor_iff.mp hu.sameOutNeighbor _).mp hadj),
    fun hadj ↦ ⟨u, v, SameNeighbor.refl D u, SameNeighbor.refl D v, hadj⟩⟩

/-- Canonical surjective homomorphism `D → D.twinQuotient`. -/
def twinQuotientHom (D : Digraph V) : D.Hom D.twinQuotient :=
  D.quotientSetoidHom D.sameNeighborSetoid

@[simp, grind =] theorem twinQuotientHom_apply (D : Digraph V) (v : V) :
    D.twinQuotientHom v = ⟦v⟧ := rfl

theorem twinQuotientHom_surjective (D : Digraph V) : Surjective D.twinQuotientHom :=
  D.toTwinClass_surjective

/-- The twin quotient `D.twinQuotient` is unconditionally twin-free for every digraph `D`. -/
theorem isTwinFree_twinQuotient (D : Digraph V) : D.twinQuotient.IsTwinFree := by
  rw [isTwinFree_iff]; intro C₁ C₂ hout hin
  refine Quotient.inductionOn₂' C₁ C₂ (fun u v hout hin ↦ Quotient.sound ?_) hout hin
  change D.SameNeighbor u v; rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
  exact ⟨fun w ↦ by simpa only [twinQuotient_adj_mk] using sameOutNeighbor_iff.mp hout ⟦w⟧,
    fun w ↦ by simpa only [twinQuotient_adj_mk] using sameInNeighbor_iff.mp hin ⟦w⟧⟩

/-- The twin quotient `D.twinQuotient` is loopless if and only if `D` is loopless. -/
theorem isLoopless_twinQuotient_iff (D : Digraph V) : D.twinQuotient.IsLoopless ↔ D.IsLoopless := by
  simp only [isLoopless_iff, Quotient.forall, twinQuotient_adj_mk]

/-- A twin class `⟦u⟧` is isolated in `D.twinQuotient` if and only if `u` is isolated in `D`. -/
theorem isIsolated_twinQuotient_mk_iff (D : Digraph V) (u : V) :
    D.twinQuotient.IsIsolated ⟦u⟧ ↔ D.IsIsolated u := by
  simp only [isIsolated_iff, Quotient.forall, twinQuotient_adj_mk]

/-- A twin-free digraph has at most one isolated vertex; hence `D.twinQuotient` has at most one
isolated twin class. -/
theorem eq_of_isIsolated_twinQuotient {D : Digraph V} {C₁ C₂ : D.TwinClass}
    (h₁ : D.twinQuotient.IsIsolated C₁) (h₂ : D.twinQuotient.IsIsolated C₂) : C₁ = C₂ :=
  isTwinFree_iff_sameNeighbor_eq.mp (isTwinFree_twinQuotient D) (h₁.sameNeighbor h₂)

end TwinQuotient

/-! ### 5. Twin-Class Permutations and the Twin Automorphism Subgroup -/

section TwinAutomorphisms
variable {V : Type*}

/-- Canonical monomorphism `Equiv.Perm C.carrier →* D.Iso D` acting inside `C.carrier` and
fixing `C.carrierᶜ` pointwise. -/
noncomputable def twinClassPerm (D : Digraph V) (C : D.TwinClass) :
    Equiv.Perm C.carrier →* D.Iso D := by
  classical
  refine
    { toFun := fun σ ↦
        { toEquiv := Equiv.Perm.ofSubtype σ
          map_rel_iff' := fun {u v} ↦ by
            have hw : ∀ w : V, D.SameNeighbor (Equiv.Perm.ofSubtype σ w) w := fun w ↦ by
              by_cases h : w ∈ C.carrier
              · exact TwinClass.sameNeighbor_of_mem_carrier
                  (by rw [Equiv.Perm.ofSubtype_apply_of_mem σ h]; exact (σ ⟨w, h⟩).2) h
              · rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ h]
            exact (sameOutNeighbor_iff.mp (hw u).sameOutNeighbor _).trans
              (sameInNeighbor_iff.mp (hw v).sameInNeighbor u) }
      map_one' := RelIso.ext fun v ↦ by simp
      map_mul' := fun σ τ ↦ RelIso.ext fun v ↦ by simp [Equiv.Perm.ofSubtype.map_mul] }

@[simp] theorem twinClassPerm_apply_coe {D : Digraph V} {C : D.TwinClass}
    (σ : Equiv.Perm C.carrier) (x : C.carrier) : D.twinClassPerm C σ (x : V) = (σ x : V) := by
  classical exact Equiv.Perm.ofSubtype_apply_coe σ x

/-- Evaluation of `D.twinClassPerm C σ` on `v ∈ C.carrier`. -/
theorem twinClassPerm_apply_of_mem {D : Digraph V} {C : D.TwinClass} (σ : Equiv.Perm C.carrier)
    {v : V} (hv : v ∈ C.carrier) : D.twinClassPerm C σ v = (σ ⟨v, hv⟩ : V) :=
  twinClassPerm_apply_coe σ ⟨v, hv⟩

/-- A permutation in `D.twinClassPerm C` fixes every vertex outside `C.carrier`. -/
@[simp] theorem twinClassPerm_apply_of_not_mem {D : Digraph V} {C : D.TwinClass}
    (σ : Equiv.Perm C.carrier) {v : V} (hv : v ∉ C.carrier) : D.twinClassPerm C σ v = v := by
  classical exact Equiv.Perm.ofSubtype_apply_of_not_mem σ hv

/-- `Digraph.twinClassPerm D C` is injective. -/
theorem injective_twinClassPerm (D : Digraph V) (C : D.TwinClass) :
    Injective (D.twinClassPerm C) := fun _ _ h ↦ Equiv.ext fun x ↦ Subtype.ext <| by
  simpa only [twinClassPerm_apply_coe] using DFunLike.congr_fun h x.1

/-- The subgroup of `D.Iso D` consisting of automorphisms supported inside `C.carrier`. -/
noncomputable def twinClassAut (D : Digraph V) (C : D.TwinClass) : Subgroup (D.Iso D) :=
  (D.twinClassPerm C).range

lemma twinClassAut_def (D : Digraph V) (C : D.TwinClass) :
    D.twinClassAut C = (D.twinClassPerm C).range := rfl

theorem mem_twinClassAut_iff {D : Digraph V} {C : D.TwinClass} {σ : D.Iso D} :
    σ ∈ D.twinClassAut C ↔ ∃ τ : Equiv.Perm C.carrier, D.twinClassPerm C τ = σ := .rfl

/-- An automorphism `σ : D.Iso D` belongs to `D.twinClassAut C` iff it fixes `(C.carrier)ᶜ`. -/
theorem mem_twinClassAut_iff_eq_self {D : Digraph V} {C : D.TwinClass} {σ : D.Iso D} :
    σ ∈ D.twinClassAut C ↔ ∀ v : V, v ∉ C.carrier → σ v = v := by
  constructor
  · rintro ⟨τ, rfl⟩ v hv; exact twinClassPerm_apply_of_not_mem τ hv
  · intro hfix
    have hmem : ∀ v : V, σ v ∈ C.carrier ↔ v ∈ C.carrier := fun v ↦
      ⟨fun hsv ↦ by_contra fun hv ↦ hv (σ.injective (congrArg σ (hfix v hv)) ▸ hsv),
       fun hv ↦ by_contra fun hsv ↦ hsv (σ.injective (hfix (σ v) hsv).symm ▸ hv)⟩
    refine ⟨Equiv.Perm.subtypePerm σ.toEquiv hmem, RelIso.ext fun v ↦ ?_⟩
    by_cases hv : v ∈ C.carrier
    · rw [twinClassPerm_apply_of_mem _ hv]; rfl
    · rw [twinClassPerm_apply_of_not_mem _ hv, hfix v hv]

/-- Canonical group isomorphism `D.twinClassAut C ≃* Equiv.Perm C.carrier`. -/
noncomputable def twinClassAutEquiv (D : Digraph V) (C : D.TwinClass) :
    D.twinClassAut C ≃* Equiv.Perm C.carrier :=
  (MulEquiv.ofBijective (D.twinClassPerm C).rangeRestrict
    ⟨fun _ _ h ↦ D.injective_twinClassPerm C (congrArg Subtype.val h),
      (D.twinClassPerm C).rangeRestrict_surjective⟩).symm

@[simp] theorem twinClassAutEquiv_symm_apply (D : Digraph V) (C : D.TwinClass)
    (τ : Equiv.Perm C.carrier) : ((D.twinClassAutEquiv C).symm τ : D.Iso D) = D.twinClassPerm C τ :=
  rfl

@[simp] theorem twinClassPerm_twinClassAutEquiv (D : Digraph V) (C : D.TwinClass)
    (σ : D.twinClassAut C) : D.twinClassPerm C (D.twinClassAutEquiv C σ) = (σ : D.Iso D) :=
  congrArg Subtype.val ((D.twinClassAutEquiv C).symm_apply_apply σ)

/-- The twin automorphism subgroup of `D`: automorphisms mapping every vertex to a twin. -/
def twinAutSubgroup (D : Digraph V) : Subgroup (D.Iso D) where
  carrier := {σ : D.Iso D | ∀ v : V, D.SameNeighbor (σ v) v}
  one_mem' v := SameNeighbor.refl D v
  mul_mem' {σ τ} hσ hτ v := (hσ (τ v)).trans (hτ v)
  inv_mem' {σ} hσ v := by have hv := hσ (σ.symm v); rw [σ.apply_symm_apply] at hv; exact hv.symm

lemma twinAutSubgroup_def (D : Digraph V) :
    (D.twinAutSubgroup : Set (D.Iso D)) = {σ : D.Iso D | ∀ v : V, D.SameNeighbor (σ v) v} := rfl

@[simp, grind =] theorem mem_twinAutSubgroup_iff {D : Digraph V} {σ : D.Iso D} :
    σ ∈ D.twinAutSubgroup ↔ ∀ v : V, D.SameNeighbor (σ v) v := .rfl

/-- `Digraph.twinAutSubgroup D` is a normal subgroup of `D.Iso D`. -/
instance normal_twinAutSubgroup (D : Digraph V) : D.twinAutSubgroup.Normal where
  conj_mem σ hσ g v := by
    simpa [RelIso.mul_apply] using (g.sameNeighbor_iff (σ (g⁻¹ v)) (g⁻¹ v)).mpr (hσ (g⁻¹ v))

/-- Every twin-class automorphism subgroup `D.twinClassAut C` lies in `D.twinAutSubgroup`. -/
theorem twinClassAut_le_twinAutSubgroup (D : Digraph V) (C : D.TwinClass) :
    D.twinClassAut C ≤ D.twinAutSubgroup := by
  rintro _ ⟨τ, rfl⟩ v; by_cases hv : v ∈ C.carrier
  · exact TwinClass.sameNeighbor_of_mem_carrier
      (by rw [twinClassPerm_apply_of_mem _ hv]; exact (τ ⟨v, hv⟩).2) hv
  · rw [twinClassPerm_apply_of_not_mem _ hv]

/-- Canonical unconditional isomorphism `D.twinAutSubgroup ≃* ∀ C, Equiv.Perm C.carrier`. -/
def twinAutSubgroupEquiv (D : Digraph V) :
    D.twinAutSubgroup ≃* ((C : D.TwinClass) → Equiv.Perm C.carrier) where
  toFun σ C := Equiv.Perm.subtypePerm σ.1.toEquiv fun v ↦ by
    change D.toTwinClass (σ.1 v) = C ↔ D.toTwinClass v = C; rw [toTwinClass_eq_iff.mpr (σ.2 v)]
  invFun f :=
    ⟨{ toEquiv := D.twinClassSigmaEquiv.trans
          ((Equiv.sigmaCongrRight f).trans D.twinClassSigmaEquiv.symm)
       map_rel_iff' := fun {u v} ↦ by
         have hu := toTwinClass_eq_iff.mp (f (D.toTwinClass u) ⟨u, rfl⟩).2
         have hv := toTwinClass_eq_iff.mp (f (D.toTwinClass v) ⟨v, rfl⟩).2
         exact (sameOutNeighbor_iff.mp hu.sameOutNeighbor _).trans
           (sameInNeighbor_iff.mp hv.sameInNeighbor u) },
     fun v ↦ toTwinClass_eq_iff.mp (f (D.toTwinClass v) ⟨v, rfl⟩).2⟩
  left_inv _ := Subtype.ext (RelIso.ext fun _ ↦ rfl)
  right_inv _ := funext fun _ ↦ Equiv.ext fun ⟨_, hv⟩ ↦ Subtype.ext (by subst hv; rfl)
  map_mul' _ _ := funext fun _ ↦ Equiv.ext fun ⟨_, _⟩ ↦ rfl

@[simp] theorem twinAutSubgroupEquiv_apply (D : Digraph V) (σ : D.twinAutSubgroup)
    (C : D.TwinClass) (x : C.carrier) : (D.twinAutSubgroupEquiv σ C x : V) = σ.1 x.1 := rfl

@[simp] theorem twinAutSubgroupEquiv_symm_apply (D : Digraph V)
    (f : (C : D.TwinClass) → Equiv.Perm C.carrier) (v : V) :
    ((D.twinAutSubgroupEquiv.symm f : D.twinAutSubgroup).1 v) =
      (f (D.toTwinClass v) ⟨v, TwinClass.mem_carrier_self D v⟩ : V) := rfl

/-- The family `D.twinClassAut` is supremum-independent in `Subgroup (D.Iso D)`. -/
theorem iSupIndep_twinClassAut (D : Digraph V) : iSupIndep D.twinClassAut := by
  rw [iSupIndep_def]; intro C; rw [disjoint_iff_inf_le]; intro σ ⟨hC, hrest⟩
  let K : Subgroup (D.Iso D) :=
    { carrier := {τ : D.Iso D | ∀ v ∈ C.carrier, τ v = v}
      one_mem' := fun _ _ ↦ rfl
      mul_mem' := fun {τ₁ τ₂} h₁ h₂ v hv ↦ by change τ₁ (τ₂ v) = v; rw [h₂ v hv, h₁ v hv]
      inv_mem' := fun {τ} h v hv ↦ τ.injective ((τ.apply_symm_apply v).trans (h v hv).symm) }
  have hle : (⨆ (C') (_ : C' ≠ C), D.twinClassAut C') ≤ K :=
    iSup_le fun C' ↦ iSup_le fun hne τ hτ v hv ↦ (mem_twinClassAut_iff_eq_self).mp hτ v
      (Set.disjoint_right.mp (TwinClass.disjoint_carrier_of_ne hne) hv)
  refine RelIso.ext fun v ↦ ?_
  by_cases hv : v ∈ C.carrier
  · exact hle hrest v hv
  · exact (mem_twinClassAut_iff_eq_self).mp hC v hv

/-- Automorphisms supported in distinct twin classes commute. -/
theorem commute_twinClassAut (D : Digraph V) :
    Pairwise fun C₁ C₂ : D.TwinClass ↦
      ∀ σ τ : D.Iso D, σ ∈ D.twinClassAut C₁ → τ ∈ D.twinClassAut C₂ → Commute σ τ := by
  intro C₁ C₂ hne σ τ hσ hτ
  have hσ' := (mem_twinClassAut_iff_eq_self).mp hσ
  have hτ' := (mem_twinClassAut_iff_eq_self).mp hτ
  refine RelIso.ext fun v ↦ ?_; change σ (τ v) = τ (σ v)
  by_cases h1 : v ∈ C₁.carrier
  · have hσ1 : σ v ∈ C₁.carrier :=
      toTwinClass_eq_iff.mpr (D.twinClassAut_le_twinAutSubgroup C₁ hσ v) |>.trans h1
    rw [hτ' v (Set.disjoint_left.mp (TwinClass.disjoint_carrier_of_ne hne) h1),
      hτ' (σ v) (Set.disjoint_left.mp (TwinClass.disjoint_carrier_of_ne hne) hσ1)]
  · by_cases h2 : v ∈ C₂.carrier
    · have hτ2 : τ v ∈ C₂.carrier :=
        toTwinClass_eq_iff.mpr (D.twinClassAut_le_twinAutSubgroup C₂ hτ v) |>.trans h2
      rw [hσ' v h1, hσ' (τ v) (Set.disjoint_right.mp (TwinClass.disjoint_carrier_of_ne hne) hτ2)]
    · simp only [hσ' v h1, hτ' v h2]

private lemma noncommProd_twinClassAut_apply {D : Digraph V} [DecidableEq D.TwinClass]
    (g : ∀ C : D.TwinClass, D.twinClassAut C) (s : Finset D.TwinClass) (comm) (v : V) :
    (s.noncommProd (fun C ↦ (g C : D.Iso D)) comm) v =
      if D.toTwinClass v ∈ s then (g (D.toTwinClass v) : D.Iso D) v else v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert C s hnot ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hnot]
    change (g C : D.Iso D) ((s.noncommProd (fun C' ↦ (g C' : D.Iso D)) _) v) = _
    rw [ih]
    by_cases hvC : D.toTwinClass v = C
    · simp only [Finset.mem_insert, hvC, true_or, ↓reduceIte, hnot]; rw [hvC]
    · by_cases hvs : D.toTwinClass v ∈ s
      · have hsame : D.SameNeighbor ((g (D.toTwinClass v) : D.Iso D) v) v :=
          D.twinClassAut_le_twinAutSubgroup (D.toTwinClass v) (g (D.toTwinClass v)).2 v
        have hnotC' : (g (D.toTwinClass v) : D.Iso D) v ∉ C.carrier := by
          rw [TwinClass.mem_carrier, toTwinClass_eq_iff.mpr hsame]; exact hvC
        simp only [Finset.mem_insert, hvC, false_or, hvs, ↓reduceIte]
        exact (mem_twinClassAut_iff_eq_self.mp (g C).2) _ hnotC'
      · simp only [Finset.mem_insert, hvC, hvs, or_self, ↓reduceIte]
        exact (mem_twinClassAut_iff_eq_self.mp (g C).2) _ hvC

/-- When `D.TwinClass` is finite, `D.twinAutSubgroup = ⨆ C, D.twinClassAut C`. -/
theorem twinAutSubgroup_eq_iSup (D : Digraph V) [Finite D.TwinClass] :
    D.twinAutSubgroup = ⨆ C : D.TwinClass, D.twinClassAut C := by
  refine le_antisymm ?_ (iSup_le fun C ↦ D.twinClassAut_le_twinAutSubgroup C)
  cases nonempty_fintype D.TwinClass; classical
  intro σ hσ
  let g : ∀ C : D.TwinClass, D.twinClassAut C :=
    fun C ↦ (D.twinClassAutEquiv C).symm (D.twinAutSubgroupEquiv ⟨σ, hσ⟩ C)
  let hcomm : ((Finset.univ : Finset D.TwinClass) : Set D.TwinClass).Pairwise
      (Commute on fun C ↦ (g C : D.Iso D)) :=
    fun C₁ _ C₂ _ hne ↦ commute_twinClassAut D hne _ _ (g C₁).2 (g C₂).2
  have hp_mem : Finset.univ.noncommProd (fun C ↦ (g C : D.Iso D)) hcomm ∈
      ⨆ C : D.TwinClass, D.twinClassAut C :=
    Subgroup.noncommProd_mem _ _ fun C _ ↦ Subgroup.mem_iSup_of_mem C (g C).2
  have hp_eq : Finset.univ.noncommProd (fun C ↦ (g C : D.Iso D)) hcomm = σ := RelIso.ext fun v ↦ by
    rw [noncommProd_twinClassAut_apply g Finset.univ hcomm v]
    simp only [Finset.mem_univ, ↓reduceIte, g, twinClassAutEquiv_symm_apply]
    rw [twinClassPerm_apply_of_mem _ (TwinClass.mem_carrier_self D v), twinAutSubgroupEquiv_apply]
  exact hp_eq ▸ hp_mem

/-- Two vertices lie in the same `D.twinAutSubgroup`-orbit iff they are twins in `D`. -/
theorem mem_orbit_twinAutSubgroup_iff {D : Digraph V} {u v : V} :
    u ∈ MulAction.orbit D.twinAutSubgroup v ↔ D.SameNeighbor u v := by
  constructor
  · rintro ⟨⟨σ, hσ⟩, rfl⟩; exact hσ v
  · intro huv; classical
    let C := D.toTwinClass v; have hv : v ∈ C.carrier := rfl
    let σ := D.twinClassPerm C (Equiv.swap ⟨v, hv⟩ ⟨u, toTwinClass_eq_iff.mpr huv⟩)
    refine ⟨⟨σ, D.twinClassAut_le_twinAutSubgroup C ⟨_, rfl⟩⟩, ?_⟩
    change σ v = u; rw [twinClassPerm_apply_of_mem _ hv]; simp

theorem orbitRel_twinAutSubgroup (D : Digraph V) :
    MulAction.orbitRel D.twinAutSubgroup V = D.sameNeighborSetoid :=
  Setoid.ext fun _ _ ↦ mem_orbit_twinAutSubgroup_iff

/-- Canonical isomorphism `(D.orbitQuotient D.twinAutSubgroup).Iso D.twinQuotient`. -/
def orbitQuotientTwinAutIso (D : Digraph V) :
    (D.orbitQuotient D.twinAutSubgroup).Iso D.twinQuotient where
  toFun := Quotient.map' id fun _ _ h ↦ mem_orbit_twinAutSubgroup_iff.mp h
  invFun := Quotient.map' id fun _ _ h ↦ mem_orbit_twinAutSubgroup_iff.mpr h
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂' a b fun u v ↦ by
    change D.twinQuotient.Adj ⟦u⟧ ⟦v⟧ ↔ (D.orbitQuotient D.twinAutSubgroup).Adj ⟦u⟧ ⟦v⟧
    rw [twinQuotient_adj_mk, orbitQuotient_adj_mk]
    exact ⟨fun hadj ↦ ⟨1, by simpa using hadj⟩,
      fun ⟨γ, hadj⟩ ↦ (sameInNeighbor_iff.mp (γ.2 v).sameInNeighbor u).mp hadj⟩

@[simp] theorem orbitQuotientTwinAutIso_apply (D : Digraph V) (v : V) :
    D.orbitQuotientTwinAutIso ⟦v⟧ = ⟦v⟧ := rfl

@[simp] theorem orbitQuotientTwinAutIso_symm_apply (D : Digraph V) (v : V) :
    D.orbitQuotientTwinAutIso.symm ⟦v⟧ = ⟦v⟧ := rfl

/-- Canonical group homomorphism `D.Iso D →* D.twinQuotient.Iso D.twinQuotient`. -/
def twinQuotientIsoHom (D : Digraph V) : (D.Iso D) →* (D.twinQuotient.Iso D.twinQuotient) where
  toFun φ :=
    { toFun := Quotient.map' φ fun u v h ↦ (φ.sameNeighbor_iff u v).mpr h
      invFun := Quotient.map' φ.symm fun u v h ↦
        (Iso.sameNeighbor_iff (D := D) (E := D) φ.symm u v).mpr h
      left_inv q := Quotient.inductionOn' q fun v ↦ congrArg D.toTwinClass (φ.symm_apply_apply v)
      right_inv q := Quotient.inductionOn' q fun v ↦ congrArg D.toTwinClass (φ.apply_symm_apply v)
      map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂' a b fun u v ↦ by
        change D.twinQuotient.Adj ⟦φ u⟧ ⟦φ v⟧ ↔ D.twinQuotient.Adj ⟦u⟧ ⟦v⟧
        simp only [twinQuotient_adj_mk, φ.map_rel_iff] }
  map_one' := RelIso.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
  map_mul' _ _ := RelIso.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl

@[simp] theorem twinQuotientIsoHom_mk (D : Digraph V) (φ : D.Iso D) (v : V) :
    D.twinQuotientIsoHom φ ⟦v⟧ = ⟦φ v⟧ := rfl

@[simp] theorem ker_twinQuotientIsoHom (D : Digraph V) :
    D.twinQuotientIsoHom.ker = D.twinAutSubgroup := by
  ext φ; rw [MonoidHom.mem_ker, RelIso.ext_iff, Quotient.forall, mem_twinAutSubgroup_iff]
  simp only [RelIso.one_apply, twinQuotientIsoHom_mk, Quotient.eq]; rfl

/-- Canonical homomorphism `(G ⧸ D.twinAutSubgroup.subgroupOf G) →*
(D.twinQuotient.Iso D.twinQuotient)` for any subgroup `G : Subgroup (D.Iso D)`. -/
def twinQuotientActHom (D : Digraph V) (G : Subgroup (D.Iso D)) :
    (G ⧸ (D.twinAutSubgroup.subgroupOf G)) →* (D.twinQuotient.Iso D.twinQuotient) :=
  QuotientGroup.lift (D.twinAutSubgroup.subgroupOf G) (D.twinQuotientIsoHom.comp G.subtype)
    (fun g hg ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        ← MonoidHom.mem_ker, ker_twinQuotientIsoHom]; exact Subgroup.mem_subgroupOf.mp hg)

@[simp] theorem twinQuotientActHom_mk_apply (D : Digraph V) (G : Subgroup (D.Iso D)) (g : G)
    (v : V) : D.twinQuotientActHom G (g : G ⧸ D.twinAutSubgroup.subgroupOf G) ⟦v⟧ =
      ⟦(g : D.Iso D) v⟧ := rfl

/-- For every subgroup `G : Subgroup (D.Iso D)`, `D.twinQuotientActHom G` is injective. -/
theorem injective_twinQuotientActHom (D : Digraph V) (G : Subgroup (D.Iso D)) :
    Injective (D.twinQuotientActHom G) := by
  rw [twinQuotientActHom, QuotientGroup.injective_lift_iff]; ext g
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
    ← MonoidHom.mem_ker, ker_twinQuotientIsoHom, Subgroup.mem_subgroupOf]

/-- Converse twin-symmetry criterion: an independent set `X` with a subgroup `H ≤ D.Iso D`
fixing `Xᶜ` pointwise and acting transitively on `X` consists of pairwise twins. -/
theorem sameNeighbor_of_isTransitive_fix_compl {D : Digraph V} {H : Subgroup (D.Iso D)}
    {X : Set V} (hindep : ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → ¬ D.Adj u v)
    (hfix : ∀ g ∈ H, ∀ v ∉ X, g v = v) (htrans : ∀ x ∈ X, ∀ y ∈ X, ∃ g ∈ H, g x = y) :
    ∀ x ∈ X, ∀ y ∈ X, D.SameNeighbor x y := by
  intro x hx y hy; obtain ⟨g, hgH, hgx⟩ := htrans x hx y hy
  rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]; refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · by_cases hw : w ∈ X
    · exact iff_of_false (hindep hx hw) (hindep hy hw)
    · simpa only [hgx, hfix g hgH w hw] using (g.map_rel_iff (a := x) (b := w)).symm
  · by_cases hw : w ∈ X
    · exact iff_of_false (hindep hw hx) (hindep hw hy)
    · simpa only [hgx, hfix g hgH w hw] using (g.map_rel_iff (a := w) (b := x)).symm

/-- Family version of the converse twin-symmetry criterion. -/
theorem sameNeighbor_of_pairwise_isTransitive_fix_compl {D : Digraph V} {ι : Type*}
    {X : ι → Set V} {H : ι → Subgroup (D.Iso D)}
    (hindep : ∀ i, ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X i → ¬ D.Adj u v)
    (hfix : ∀ i, ∀ g ∈ H i, ∀ v ∉ X i, g v = v)
    (htrans : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, ∃ g ∈ H i, g x = y) :
    ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, D.SameNeighbor x y :=
  fun i ↦ sameNeighbor_of_isTransitive_fix_compl (hindep i) (hfix i) (htrans i)

/-- Pairwise disjointness of supports `X i` with `(X i)ᶜ` fixed by `H i` makes elements from
distinct subgroups `H i` and `H j` commute. -/
theorem commute_of_disjoint_fix_compl {D : Digraph V} {ι : Type*}
    {X : ι → Set V} {H : ι → Subgroup (D.Iso D)} (hdisj : Pairwise (Disjoint on X))
    (hfix : ∀ i, ∀ g ∈ H i, ∀ v ∉ X i, g v = v) :
    Pairwise fun i j : ι ↦ ∀ g h : D.Iso D, g ∈ H i → h ∈ H j → Commute g h := by
  intro i j hij g h hg hh; refine RelIso.ext fun v ↦ ?_; change g (h v) = h (g v)
  by_cases hi : v ∈ X i
  · have hgi : g v ∈ X i := by_contra fun hgv ↦
      hgv ((g.injective (hfix i g hg (g v) hgv)).symm ▸ hi)
    rw [hfix j h hh v (Set.disjoint_left.mp (hdisj hij) hi),
      hfix j h hh (g v) (Set.disjoint_left.mp (hdisj hij) hgi)]
  · by_cases hj : v ∈ X j
    · have hhj : h v ∈ X j := by_contra fun hhv ↦
        hhv ((h.injective (hfix j h hh (h v) hhv)).symm ▸ hj)
      rw [hfix i g hg v hi, hfix i g hg (h v) (Set.disjoint_right.mp (hdisj hij) hhj)]
    · simp only [hfix i g hg v hi, hfix j h hh v hj]

/-- Pairwise disjointness of supports `X i` with `(X i)ᶜ` fixed by `H i` makes `H`
supremum-independent in `Subgroup (D.Iso D)`. -/
theorem iSupIndep_of_pairwise_disjoint_fix_compl {D : Digraph V} {ι : Type*}
    {X : ι → Set V} {H : ι → Subgroup (D.Iso D)} (hdisj : Pairwise (Disjoint on X))
    (hfix : ∀ i, ∀ g ∈ H i, ∀ v ∉ X i, g v = v) : iSupIndep H := by
  rw [iSupIndep_def]; intro i; rw [disjoint_iff_inf_le]; intro σ ⟨hi, hrest⟩
  let K : Subgroup (D.Iso D) :=
    { carrier := {τ : D.Iso D | ∀ v ∈ X i, τ v = v}, one_mem' := fun _ _ ↦ rfl
      mul_mem' := fun {τ₁ τ₂} h₁ h₂ v hv ↦ by change τ₁ (τ₂ v) = v; rw [h₂ v hv, h₁ v hv]
      inv_mem' := fun {τ} h v hv ↦ τ.injective ((τ.apply_symm_apply v).trans (h v hv).symm) }
  have hle : (⨆ (j) (_ : j ≠ i), H j) ≤ K :=
    iSup_le fun j ↦ iSup_le fun hji τ hτ v hv ↦ hfix j τ hτ v (Set.disjoint_right.mp (hdisj hji) hv)
  refine RelIso.ext fun v ↦ ?_; by_cases hv : v ∈ X i
  · exact hle hrest v hv
  · exact hfix i σ hi v hv

/-- Under pairwise disjointness of supports `X i` with `(X i)ᶜ` fixed by `H i` and `[Fintype ι]`,
`Subgroup.noncommPiCoprod` yields `(∀ i, H i) ≃* ↥(⨆ i, H i)`. -/
noncomputable def disjointSuppPiEquiv {D : Digraph V} {ι : Type*}
    [Fintype ι] {X : ι → Set V} {H : ι → Subgroup (D.Iso D)} (hdisj : Pairwise (Disjoint on X))
    (hfix : ∀ i, ∀ g ∈ H i, ∀ v ∉ X i, g v = v) : (∀ i, H i) ≃* ↥(⨆ i, H i) := by
  let f := Subgroup.noncommPiCoprod (commute_of_disjoint_fix_compl hdisj hfix)
  refine (MulEquiv.ofBijective (f.codRestrict (⨆ i, H i) fun x ↦ by
    rw [← Subgroup.noncommPiCoprod_range (hcomm := commute_of_disjoint_fix_compl hdisj hfix)]
    exact ⟨x, rfl⟩) ⟨fun x y h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩)
  · exact Subgroup.injective_noncommPiCoprod_of_iSupIndep
      (iSupIndep_of_pairwise_disjoint_fix_compl hdisj hfix) (congrArg Subtype.val h)
  · rw [← Subgroup.noncommPiCoprod_range (hcomm := commute_of_disjoint_fix_compl hdisj hfix)] at hy
    obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩

theorem disjointSuppPiEquiv_apply_coe {D : Digraph V} {ι : Type*} [Fintype ι] {X : ι → Set V}
    {H : ι → Subgroup (D.Iso D)} (hdisj : Pairwise (Disjoint on X))
    (hfix : ∀ i, ∀ g ∈ H i, ∀ v ∉ X i, g v = v) (f : ∀ i, H i) :
    ((D.disjointSuppPiEquiv hdisj hfix f : ↥(⨆ i, H i)) : D.Iso D) =
      Subgroup.noncommPiCoprod (commute_of_disjoint_fix_compl hdisj hfix) f := rfl

@[simp] theorem disjointSuppPiEquiv_mulSingle {D : Digraph V} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Set V} {H : ι → Subgroup (D.Iso D)} (hdisj : Pairwise (Disjoint on X))
    (hfix : ∀ i, ∀ g ∈ H i, ∀ v ∉ X i, g v = v) (i : ι) (g : H i) :
    ((D.disjointSuppPiEquiv hdisj hfix (Pi.mulSingle i g) : ↥(⨆ i, H i)) : D.Iso D) =
      (g : D.Iso D) := by
  rw [disjointSuppPiEquiv_apply_coe, Subgroup.noncommPiCoprod_mulSingle]

private lemma noncommProd_fix_compl_apply_of_not_mem {D : Digraph V} {ι : Type*}
    {H : ι → Subgroup (D.Iso D)} (X : ι → Set V)
    (hfix : ∀ i, ∀ g ∈ H i, ∀ v ∉ X i, g v = v) (f : ∀ i, H i) (s : Finset ι) (comm)
    {v : V} (hv : ∀ j ∈ s, v ∉ X j) :
    (s.noncommProd (fun j ↦ (f j : D.Iso D)) comm) v = v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hnot ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hnot]
    change (f j : D.Iso D) ((s.noncommProd (fun k ↦ (f k : D.Iso D)) _) v) = v
    rw [ih _ fun k hk ↦ hv k (Finset.mem_insert_of_mem hk),
      hfix j _ (f j).2 v (hv j (Finset.mem_insert_self j s))]

private lemma noncommProd_fix_compl_apply_of_mem {D : Digraph V} {ι : Type*}
    {X : ι → Set V} {H : ι → Subgroup (D.Iso D)} (hdisj : Pairwise (Disjoint on X))
    (hfix : ∀ i, ∀ g ∈ H i, ∀ v ∉ X i, g v = v) (f : ∀ i, H i) (s : Finset ι) (comm)
    {i : ι} (his : i ∈ s) {v : V} (hv : v ∈ X i) :
    (s.noncommProd (fun j ↦ (f j : D.Iso D)) comm) v = (f i : D.Iso D) v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd his (Finset.notMem_empty i)
  | insert j s hnot ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hnot]
    change (f j : D.Iso D) ((s.noncommProd (fun k ↦ (f k : D.Iso D)) _) v) = (f i : D.Iso D) v
    rcases Finset.mem_insert.mp his with rfl | his'
    · rw [noncommProd_fix_compl_apply_of_not_mem X hfix f s _ fun k hks hvk ↦
        Set.disjoint_left.mp (hdisj fun (heq : i = k) ↦ hnot (heq ▸ hks)) hv hvk]
    · rw [ih _ his']
      have hne : i ≠ j := fun heq ↦ hnot (heq ▸ his')
      have hfv : (f i : D.Iso D) v ∉ X j := Set.disjoint_left.mp (hdisj hne) <| by
        by_contra hnoti
        exact hnoti (((f i : D.Iso D).injective (hfix i _ (f i).2 _ hnoti)).symm ▸ hv)
      exact hfix j _ (f j).2 _ hfv

/-- Evaluation of `disjointSuppPiEquiv` on a vertex `v ∈ X i`. -/
theorem disjointSuppPiEquiv_apply_of_mem {D : Digraph V} {ι : Type*} [Fintype ι] {X : ι → Set V}
    {H : ι → Subgroup (D.Iso D)} (hdisj : Pairwise (Disjoint on X))
    (hfix : ∀ i, ∀ g ∈ H i, ∀ v ∉ X i, g v = v) (f : ∀ i, H i) {i : ι} {v : V} (hv : v ∈ X i) :
    ((D.disjointSuppPiEquiv hdisj hfix f : ↥(⨆ i, H i)) : D.Iso D) v = (f i : D.Iso D) v := by
  rw [disjointSuppPiEquiv_apply_coe, Subgroup.noncommPiCoprod_apply]
  exact noncommProd_fix_compl_apply_of_mem hdisj hfix f Finset.univ _ (Finset.mem_univ i) hv

/-- Evaluation of `disjointSuppPiEquiv` on a vertex outside `⋃ i, X i`. -/
theorem disjointSuppPiEquiv_apply_of_not_mem {D : Digraph V} {ι : Type*} [Fintype ι]
    {X : ι → Set V} {H : ι → Subgroup (D.Iso D)} (hdisj : Pairwise (Disjoint on X))
    (hfix : ∀ i, ∀ g ∈ H i, ∀ v ∉ X i, g v = v) (f : ∀ i, H i) {v : V} (hv : ∀ i, v ∉ X i) :
    ((D.disjointSuppPiEquiv hdisj hfix f : ↥(⨆ i, H i)) : D.Iso D) v = v := by
  rw [disjointSuppPiEquiv_apply_coe, Subgroup.noncommPiCoprod_apply]
  exact noncommProd_fix_compl_apply_of_not_mem X hfix f Finset.univ _ fun j _ ↦ hv j

/-- Evaluation of `(disjointSuppPiEquiv hdisj hfix).symm g i` on `v ∈ X i`. -/
theorem disjointSuppPiEquiv_symm_apply_of_mem {D : Digraph V} {ι : Type*} [Fintype ι]
    {X : ι → Set V} {H : ι → Subgroup (D.Iso D)} (hdisj : Pairwise (Disjoint on X))
    (hfix : ∀ i, ∀ g ∈ H i, ∀ v ∉ X i, g v = v) (g : ↥(⨆ i, H i)) {i : ι} {v : V}
    (hv : v ∈ X i) :
    (((D.disjointSuppPiEquiv hdisj hfix).symm g i : H i) : D.Iso D) v = (g : D.Iso D) v := by
  rw [← disjointSuppPiEquiv_apply_of_mem hdisj hfix ((D.disjointSuppPiEquiv hdisj hfix).symm g) hv,
    MulEquiv.apply_symm_apply]

/-- When independent blocks `X i` carry transitive subgroups `H i` fixing `(X i)ᶜ`, `⨆ i, H i`
lies in `D.twinAutSubgroup`. -/
theorem le_twinAutSubgroup_of_pairwise_isTransitive_fix_compl {D : Digraph V} {ι : Type*}
    {X : ι → Set V} {H : ι → Subgroup (D.Iso D)}
    (hindep : ∀ i, ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X i → ¬ D.Adj u v)
    (hfix : ∀ i, ∀ g ∈ H i, ∀ v ∉ X i, g v = v)
    (htrans : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, ∃ g ∈ H i, g x = y) : ⨆ i, H i ≤ D.twinAutSubgroup := by
  refine iSup_le fun i g hg v ↦ ?_; by_cases hv : v ∈ X i
  · have hgv : g v ∈ X i :=
      by_contra fun hgv ↦ hgv ((g.injective (hfix i g hg (g v) hgv)).symm ▸ hv)
    exact sameNeighbor_of_pairwise_isTransitive_fix_compl hindep hfix htrans i (g v) hgv v hv
  · rw [hfix i g hg v hv]

end TwinAutomorphisms
/-! ### 6. Concrete Witnesses on `Fin 2`, `Fin 3`, and `Fin 4` -/
section Witnesses
/-- On `Fin 2`, the empty digraph `⊥` collapses to a unique twin equivalence class. -/
theorem twinClass_bot_fin_two_unique : Nonempty (Unique (⊥ : Digraph (Fin 2)).TwinClass) := by
  refine ⟨{ default := ⟦0⟧, uniq := fun C ↦ Quotient.inductionOn' C fun v ↦ Quotient.sound ?_ }⟩
  change (⊥ : Digraph (Fin 2)).SameNeighbor v 0
  rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]; simp

/-- On `Fin 2`, `0 → 1` has two distinct twin classes and is isomorphic to its twin quotient. -/
theorem exists_fin_two_twinQuotient_iso_self :
    ∃ D : Digraph (Fin 2), D.toTwinClass 0 ≠ D.toTwinClass 1 ∧ Nontrivial D.TwinClass ∧
      Nonempty (D.twinQuotient.Iso D) := by
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  have hnotOut : ¬ D.SameOutNeighbor 0 1 := fun h ↦
    Fin.zero_ne_one ((sameOutNeighbor_iff.mp h 1).mp ⟨rfl, rfl⟩).1.symm
  have hne : D.toTwinClass 0 ≠ D.toTwinClass 1 :=
    fun heq ↦ hnotOut (toTwinClass_eq_iff.mp heq).sameOutNeighbor
  have htf : D.IsTwinFree := fun u v hout _ ↦ by
    fin_cases u <;> fin_cases v <;>
      first | rfl | exact (hnotOut hout).elim | exact (hnotOut hout.symm).elim
  let φ : D.twinQuotient.Iso D :=
    { toFun := Quotient.lift id fun _ _ h ↦ htf h.sameOutNeighbor h.sameInNeighbor
      invFun := D.toTwinClass, left_inv q := Quotient.inductionOn' q fun _ ↦ rfl, right_inv _ := rfl
      map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂' a b fun u v ↦ by
        change D.Adj u v ↔ D.twinQuotient.Adj ⟦u⟧ ⟦v⟧; exact twinQuotient_adj_mk.symm }
  exact ⟨D, hne, ⟨⟨D.toTwinClass 0, D.toTwinClass 1, hne⟩⟩, ⟨φ⟩⟩

/-- On `Fin 3`, `0 → 2`, `1 → 2` identifies `0` and `1` as twins distinct from `2`, giving a
nontrivial twin automorphism subgroup `D.twinAutSubgroup`. -/
theorem exists_fin_three_nontrivial_twinAutSubgroup :
    ∃ D : Digraph (Fin 3), D.SameNeighbor 0 1 ∧ ¬ D.SameNeighbor 0 2 ∧
      Nontrivial D.twinAutSubgroup ∧ Nontrivial D.TwinClass := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∨ u = 1) ∧ v = 2⟩
  have h01 : D.SameNeighbor 0 1 := by
    rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
    exact ⟨fun w ↦ by fin_cases w <;> simp [D], fun w ↦ by fin_cases w <;> simp [D]⟩
  have h02 : ¬ D.SameNeighbor 0 2 := fun h ↦ by
    have h22 : D.Adj 2 2 := (sameOutNeighbor_iff.mp h.sameOutNeighbor 2).mp ⟨Or.inl rfl, rfl⟩
    rcases h22.1 with h20 | h21 <;> exact absurd ‹_› (by decide)
  let σ : D.Iso D := ⟨Equiv.swap 0 1, fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  have hσ_mem : σ ∈ D.twinAutSubgroup := fun v ↦ by
    fin_cases v <;> first | exact h01.symm | exact h01 | exact SameNeighbor.refl D 2
  have hσ_ne : (⟨σ, hσ_mem⟩ : D.twinAutSubgroup) ≠ 1 := fun h ↦ Fin.zero_ne_one
    ((congrArg (fun τ : D.twinAutSubgroup ↦ τ.1 0) h).symm.trans (Equiv.swap_apply_left 0 1))
  exact ⟨D, h01, h02, ⟨⟨⟨σ, hσ_mem⟩, 1, hσ_ne⟩⟩,
    ⟨⟨D.toTwinClass 0, D.toTwinClass 2, mt toTwinClass_eq_iff.mp h02⟩⟩⟩

/-- On `K_{2,2}` (`Fin 4`), the normal subgroup `N = ⟨(0 1)(2 3)⟩ ≤ ⊤` witnesses that
`Digraph.orbitQuotientActHom` need not be injective for an arbitrary normal subgroup. -/
theorem exists_fin_four_not_injective_orbitQuotientActHom :
    ∃ (D : Digraph (Fin 4)) (N G : Subgroup (D.Iso D)) (hNG : N ≤ G)
      (_ : (N.subgroupOf G).Normal), Nontrivial N ∧ ¬ Injective (D.orbitQuotientActHom hNG) := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦ (u.val < 2) ≠ (v.val < 2)⟩
  let σ₀ : D.Iso D := ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
    fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  let τ₀ : D.Iso D := ⟨Equiv.swap 0 1, fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  let N : Subgroup (D.Iso D) := Subgroup.zpowers σ₀
  let G : Subgroup (D.Iso D) := ⊤
  have hσ₀_central : ∀ g : D.Iso D, g * σ₀ = σ₀ * g := fun g ↦ by
    have h23 : ∀ k : Fin 4, D.Adj 0 k → (((g k).val < 2 ↔ (g 0).val < 2) ↔ False) := fun k hk ↦ by
      have h : ((g 0).val < 2) ≠ ((g k).val < 2) := (g.map_rel_iff (a := 0) (b := k)).mpr hk
      by_cases h0 : (g 0).val < 2 <;> simp_all
    have hpart : ∀ x : Fin 4, ((g x).val < 2 ↔ (g 0).val < 2) ↔ (x.val < 2) := fun x ↦ by
      fin_cases x <;> dsimp
      · simp
      · have h := mt (g.map_rel_iff (a := 0) (b := 1)).mp (by decide : ¬ D.Adj 0 1)
        simp only [D, ne_eq, not_not] at h; simp [h]
      · simpa using h23 2 (by decide)
      · simpa using h23 3 (by decide)
    refine RelIso.ext fun x ↦ ?_; change g (σ₀ x) = σ₀ (g x)
    have hsum : ∀ a b : Fin 4, a ≠ b → (a.val < 2 ↔ b.val < 2) → σ₀ a = b := fun a b hab heq ↦ by
      fin_cases a <;> fin_cases b <;> revert hab heq <;> decide
    have hgx_ne : g (σ₀ x) ≠ g x := g.injective.ne (by fin_cases x <;> decide)
    have heqv : ((g (σ₀ x)).val < 2) ↔ ((g x).val < 2) := by
      have hσx : (σ₀ x).val < 2 ↔ x.val < 2 := by fin_cases x <;> decide
      have h3 := ((hpart (σ₀ x)).trans hσx).trans (hpart x).symm
      by_cases hb : (g 0).val < 2
      · simpa only [hb, iff_true] using h3
      · exact not_iff_not.mp (by simpa only [hb, iff_false] using h3)
    exact (hsum (g x) (g (σ₀ x)) hgx_ne.symm heqv.symm).symm
  have hN_normal : N.Normal := ⟨fun x hx g ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [(Commute.zpow_right (hσ₀_central g) k).eq, mul_inv_cancel_right]
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
  have hN_nontrivial : Nontrivial N := ⟨⟨⟨σ₀, Subgroup.mem_zpowers σ₀⟩, 1, fun h ↦
    absurd (DFunLike.congr_fun (congrArg Subtype.val h) 0) (by decide)⟩⟩
  have hNG : N ≤ G := le_top
  have hnot_inj : ¬ Injective (D.orbitQuotientActHom hNG) := by
    intro hinj; let gτ : G := ⟨τ₀, trivial⟩
    have himg : D.orbitQuotientActHom hNG (gτ : G ⧸ N.subgroupOf G) = 1 := by
      refine RelIso.ext fun q ↦ Quotient.inductionOn' q fun x ↦ ?_
      rw [orbitQuotientActHom_mk_apply, RelIso.one_apply]
      refine Quotient.sound ?_; change τ₀ x ∈ MulAction.orbit N x
      fin_cases x <;> first
        | exact ⟨⟨σ₀, Subgroup.mem_zpowers σ₀⟩, by decide⟩
        | exact ⟨1, by decide⟩
    have hcoset : (gτ : G ⧸ N.subgroupOf G) = 1 := hinj (himg.trans (map_one _).symm)
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hcoset
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hcoset
    have hsq : σ₀ ^ 2 = 1 := RelIso.ext fun x ↦ by fin_cases x <;> decide
    have hpow : σ₀ ^ k = 1 ∨ σ₀ ^ k = σ₀ := by
      rcases (show k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 by omega) with hk0 | hk1
      · left; rw [hk0, zpow_mul, zpow_ofNat, hsq, one_zpow]
      · right; rw [hk1, zpow_add, zpow_mul, zpow_ofNat, hsq, one_zpow, one_mul, zpow_one]
    rcases hpow with hk1 | hkσ
    · rw [hk1] at hk; exact absurd (DFunLike.congr_fun hk 0) (by decide)
    · rw [hkσ] at hk; exact absurd (DFunLike.congr_fun hk 2) (by decide)
  exact ⟨D, N, G, hNG, hN_normal.subgroupOf G, hN_nontrivial, hnot_inj⟩
end Witnesses
end Digraph
