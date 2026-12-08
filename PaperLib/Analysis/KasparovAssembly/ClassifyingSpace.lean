/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ClassifyingSpace.BalancedProduct
public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.MetricSpace.CATZero

import Mathlib.Analysis.Convex.Contractible
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Transfer
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated

/-!
# Subgroup Families, Classifying Spaces $E_{\mathcal{F}}(G)$, and Assembly Group Classes

Foundations (under standard Lean axioms) for equivariant classifying spaces and the proved
Baum--Connes and Farrell--Jones group classes.

## Main declarations

* Subgroup families & virtually cyclic classification: `TauCeti.IsSubgroupFamily`,
  `TauCeti.IsClosedSubgroupFamily`, `TauCeti.trivialSubgroupFamily`,
  `TauCeti.finiteSubgroupFamily`, `TauCeti.compactSubgroupFamily`,
  `TauCeti.IsVirtuallyCyclicGroup`, `TauCeti.virtuallyCyclicSubgroupFamily`,
  `TauCeti.isVirtuallyCyclicGroup_torsionFree_equiv`
* Classifying spaces $E_{\mathcal{F}}(G)$: `TauCeti.IsClassifyingGSpace`,
  `TauCeti.IsClosedClassifyingGSpace`, `TauCeti.IsProperClassifyingGSpace` ($\underline{E}G$),
  `TauCeti.IsVirtuallyCyclicClassifyingGSpace` ($E_{\mathcal{VCYC}}(G)$),
  `TauCeti.isProperClassifyingGSpace_punit_of_compactSpace`,
  `TauCeti.isProperClassifyingGSpace_real_int`,
  `TauCeti.not_isVirtuallyCyclicClassifyingGSpace_real_int`
* Assembly group classes: `TauCeti.IsATMenablyProper`, `TauCeti.IsWordHyperbolicGroup`,
  `TauCeti.IsCATZeroGroup`, `TauCeti.IsAlmostConnectedRealLieGroup`,
  `TauCeti.glZeroLocus`, `TauCeti.HasTrivialGeometricUnipotentRadical`,
  `TauCeti.IsReductiveLocalFieldGroup`, `TauCeti.locallyCompactSpace_generalLinearGroup`,
  `TauCeti.isReductiveLocalFieldGroup_gl`,
  `TauCeti.not_hasTrivialGeometricUnipotentRadical_unipotent2`,
  `TauCeti.IsGraphProductGroup`, `TauCeti.InFarrellJonesClass`,
  `TauCeti.inFarrellJonesClass_of_finite`, `TauCeti.inFarrellJonesClass_multiplicative_int`,
  `TauCeti.inFarrellJonesClass_freeGroup`
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Manifold ContDiff Matrix

namespace TauCeti

universe u v

/-! ## Section 1: Subgroup Families and Virtually Cyclic Classification -/

section SubgroupFamilies

/-- A collection $\mathcal{F}$ of subgroups of $G$ is a **subgroup family** if it is nonempty,
closed under passing to subgroups, and closed under conjugation in $G$. -/
def IsSubgroupFamily {G : Type*} [Group G] (ℱ : Set (Subgroup G)) : Prop :=
  ℱ.Nonempty ∧
    (∀ {H K : Subgroup G}, H ∈ ℱ → K ≤ H → K ∈ ℱ) ∧
    (∀ (g : G) {H : Subgroup G}, H ∈ ℱ → Subgroup.map (MulAut.conj g).toMonoidHom H ∈ ℱ)

@[simp, grind =]
theorem isSubgroupFamily_iff {G : Type*} [Group G] (ℱ : Set (Subgroup G)) :
    IsSubgroupFamily ℱ ↔
      ℱ.Nonempty ∧
        (∀ {H K : Subgroup G}, H ∈ ℱ → K ≤ H → K ∈ ℱ) ∧
        (∀ (g : G) {H : Subgroup G}, H ∈ ℱ → Subgroup.map (MulAut.conj g).toMonoidHom H ∈ ℱ) :=
  Iff.rfl

/-- Every subgroup family contains the trivial subgroup $\bot$. -/
theorem IsSubgroupFamily.bot_mem {G : Type*} [Group G] {ℱ : Set (Subgroup G)}
    (hℱ : IsSubgroupFamily ℱ) : (⊥ : Subgroup G) ∈ ℱ :=
  let ⟨_, hH⟩ := hℱ.1; hℱ.2.1 hH bot_le

/-- A collection $\mathcal{F}$ of subgroups of a topological group $G$ is a **closed subgroup
family** if it is nonempty, consists of closed subgroups, is closed under passing to closed
subgroups, and is invariant under conjugation. -/
def IsClosedSubgroupFamily {G : Type*} [Group G] [TopologicalSpace G]
    (ℱ : Set (Subgroup G)) : Prop :=
  ℱ.Nonempty ∧
    (∀ {H : Subgroup G}, H ∈ ℱ → IsClosed (H : Set G)) ∧
    (∀ {H K : Subgroup G}, H ∈ ℱ → IsClosed (K : Set G) → K ≤ H → K ∈ ℱ) ∧
    (∀ (g : G) {H : Subgroup G}, H ∈ ℱ → Subgroup.map (MulAut.conj g).toMonoidHom H ∈ ℱ)

@[simp, grind =]
theorem isClosedSubgroupFamily_iff {G : Type*} [Group G] [TopologicalSpace G]
    (ℱ : Set (Subgroup G)) :
    IsClosedSubgroupFamily ℱ ↔
      ℱ.Nonempty ∧
        (∀ {H : Subgroup G}, H ∈ ℱ → IsClosed (H : Set G)) ∧
        (∀ {H K : Subgroup G}, H ∈ ℱ → IsClosed (K : Set G) → K ≤ H → K ∈ ℱ) ∧
        (∀ (g : G) {H : Subgroup G}, H ∈ ℱ → Subgroup.map (MulAut.conj g).toMonoidHom H ∈ ℱ) :=
  Iff.rfl

/-- On a discrete group, closed subgroup families coincide with ordinary subgroup families. -/
theorem isClosedSubgroupFamily_iff_isSubgroupFamily {G : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (ℱ : Set (Subgroup G)) :
    IsClosedSubgroupFamily ℱ ↔ IsSubgroupFamily ℱ :=
  ⟨fun h ↦ ⟨h.1, fun hH hKH ↦ h.2.2.1 hH (isClosed_discrete _) hKH, h.2.2.2⟩,
    fun h ↦ ⟨h.1, fun _ ↦ isClosed_discrete _, fun hH _ hKH ↦ h.2.1 hH hKH, h.2.2⟩⟩

/-- In a $T_1$ topological group, every closed subgroup family contains $\bot$. -/
theorem IsClosedSubgroupFamily.bot_mem {G : Type*} [Group G] [TopologicalSpace G] [T1Space G]
    {ℱ : Set (Subgroup G)} (hℱ : IsClosedSubgroupFamily ℱ) : (⊥ : Subgroup G) ∈ ℱ :=
  let ⟨_, hH⟩ := hℱ.1
  hℱ.2.2.1 hH (Subgroup.coe_bot (G := G) ▸ isClosed_singleton) bot_le

/-- The trivial subgroup family $\{\bot\}$ of a group $G$. -/
def trivialSubgroupFamily (G : Type*) [Group G] : Set (Subgroup G) := {(⊥ : Subgroup G)}

theorem trivialSubgroupFamily_def (G : Type*) [Group G] :
    trivialSubgroupFamily G = {(⊥ : Subgroup G)} := rfl

@[simp, grind =]
theorem mem_trivialSubgroupFamily_iff {G : Type*} [Group G] (H : Subgroup G) :
    H ∈ trivialSubgroupFamily G ↔ H = ⊥ := Iff.rfl

/-- The trivial subgroup family $\{\bot\}$ is a subgroup family of every group $G$. -/
theorem isSubgroupFamily_trivial (G : Type*) [Group G] :
    IsSubgroupFamily (trivialSubgroupFamily G) :=
  ⟨⟨⊥, rfl⟩, fun {_ _} hH hKH ↦ le_bot_iff.mp (hKH.trans_eq hH), fun _ {_} hH ↦ by
    rw [mem_trivialSubgroupFamily_iff] at hH ⊢; exact hH.symm ▸ Subgroup.map_bot _⟩

/-- The family $\mathcal{FIN}(G)$ of finite subgroups of a group $G$. -/
def finiteSubgroupFamily (G : Type*) [Group G] : Set (Subgroup G) := {H : Subgroup G | Finite H}

theorem finiteSubgroupFamily_def (G : Type*) [Group G] :
    finiteSubgroupFamily G = {H : Subgroup G | Finite H} := rfl

@[simp, grind =]
theorem mem_finiteSubgroupFamily_iff {G : Type*} [Group G] (H : Subgroup G) :
    H ∈ finiteSubgroupFamily G ↔ Finite H := Iff.rfl

/-- The family $\mathcal{FIN}(G)$ of finite subgroups is a subgroup family of every group $G$. -/
theorem isSubgroupFamily_finite (G : Type*) [Group G] :
    IsSubgroupFamily (finiteSubgroupFamily G) := by
  refine ⟨⟨⊥, inferInstanceAs (Finite (⊥ : Subgroup G))⟩,
    fun {H _} hH hKH ↦ ?_, fun g {H} hH ↦ ?_⟩
  · have : Finite H := hH
    exact Finite.of_injective (Subgroup.inclusion hKH) (Subgroup.inclusion_injective hKH)
  · have : Finite H := hH
    exact Finite.of_equiv H ((MulAut.conj g).subgroupMap H).toEquiv

/-- For a torsion-free group $G$, $\mathcal{FIN}(G)$ collapses to $\{\bot\}$. -/
theorem finiteSubgroupFamily_eq_trivialSubgroupFamily_of_isMulTorsionFree (G : Type*) [Group G]
    [IsMulTorsionFree G] : finiteSubgroupFamily G = trivialSubgroupFamily G := by
  ext H
  simp only [mem_finiteSubgroupFamily_iff, mem_trivialSubgroupFamily_iff,
    Subgroup.eq_bot_iff_forall]
  refine ⟨fun hH g hg ↦ ?_, fun hH ↦ ?_⟩
  · have : Finite H := hH
    obtain ⟨k, hk, hpow⟩ := exists_zpow_eq_one (⟨g, hg⟩ : H)
    exact (IsMulTorsionFree.zpow_eq_one_iff_left hk).mp (congrArg Subtype.val hpow)
  · rw [← Subgroup.eq_bot_iff_forall] at hH
    exact hH ▸ inferInstanceAs (Finite (⊥ : Subgroup G))

/-- The family of compact closed subgroups of a topological group $G$. -/
def compactSubgroupFamily (G : Type*) [Group G] [TopologicalSpace G] : Set (Subgroup G) :=
  {H : Subgroup G | IsClosed (H : Set G) ∧ IsCompact (H : Set G)}

theorem compactSubgroupFamily_def (G : Type*) [Group G] [TopologicalSpace G] :
    compactSubgroupFamily G = {H : Subgroup G | IsClosed (H : Set G) ∧ IsCompact (H : Set G)} := rfl

@[simp, grind =]
theorem mem_compactSubgroupFamily_iff {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    H ∈ compactSubgroupFamily G ↔ IsClosed (H : Set G) ∧ IsCompact (H : Set G) := Iff.rfl

/-- On a discrete group $G$, `compactSubgroupFamily G` coincides with `finiteSubgroupFamily G`. -/
theorem compactSubgroupFamily_eq_finiteSubgroupFamily (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : compactSubgroupFamily G = finiteSubgroupFamily G := by
  ext H; simp [isClosed_discrete, isCompact_iff_finite, Set.Finite]

/-- For every $T_1$ topological group $G$, compact closed subgroups form a closed subgroup
family. -/
theorem isClosedSubgroupFamily_compactSubgroupFamily (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] : IsClosedSubgroupFamily (compactSubgroupFamily G) := by
  refine ⟨⟨⊥, ?_⟩, fun hH ↦ hH.1, fun hH hK hKH ↦ ⟨hK, hH.2.of_isClosed_subset hK hKH⟩,
    fun g {H} hH ↦ ?_⟩
  · rw [mem_compactSubgroupFamily_iff, Subgroup.coe_bot]
    exact ⟨isClosed_singleton, isCompact_singleton⟩
  · let e : G ≃ₜ G := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
    have he : ((Subgroup.map (MulAut.conj g).toMonoidHom H : Subgroup G) : Set G) =
        e '' (H : Set G) := by ext x; simp [e, MulAut.conj_apply]
    rw [mem_compactSubgroupFamily_iff, he]
    exact ⟨e.isClosed_image.mpr hH.1, hH.2.image e.continuous⟩

/-- A group $V$ is **virtually cyclic** if it contains a cyclic subgroup of finite index. -/
def IsVirtuallyCyclicGroup (V : Type*) [Group V] : Prop :=
  ∃ C : Subgroup V, IsCyclic C ∧ C.FiniteIndex

@[simp, grind =]
theorem isVirtuallyCyclicGroup_iff (V : Type*) [Group V] :
    IsVirtuallyCyclicGroup V ↔ ∃ C : Subgroup V, IsCyclic C ∧ C.FiniteIndex := Iff.rfl

/-- Equivalence between `TauCeti.IsVirtuallyCyclicGroup` and `Group.IsVirtuallyCyclic`. -/
theorem isVirtuallyCyclicGroup_iff_group_isVirtuallyCyclic (V : Type*) [Group V] :
    IsVirtuallyCyclicGroup V ↔ Group.IsVirtuallyCyclic V :=
  (Group.isVirtuallyCyclic_iff (G := V)).symm

/-- Every cyclic group is virtually cyclic. -/
theorem isVirtuallyCyclicGroup_of_isCyclic (V : Type*) [Group V] [IsCyclic V] :
    IsVirtuallyCyclicGroup V :=
  (isVirtuallyCyclicGroup_iff_group_isVirtuallyCyclic V).mpr inferInstance

/-- Every finite group is virtually cyclic. -/
theorem isVirtuallyCyclicGroup_of_finite (V : Type*) [Group V] [Finite V] :
    IsVirtuallyCyclicGroup V :=
  (isVirtuallyCyclicGroup_iff_group_isVirtuallyCyclic V).mpr inferInstance

/-- Virtually cyclic groups are preserved under injective group homomorphisms. -/
theorem IsVirtuallyCyclicGroup.of_injective {V W : Type*} [Group V] [Group W]
    (hW : IsVirtuallyCyclicGroup W) {f : V →* W} (hf : Function.Injective f) :
    IsVirtuallyCyclicGroup V := by
  have : Group.IsVirtuallyCyclic W := (isVirtuallyCyclicGroup_iff_group_isVirtuallyCyclic W).mp hW
  exact (isVirtuallyCyclicGroup_iff_group_isVirtuallyCyclic V).mpr (.of_injective f hf)

/-- The family $\mathcal{VCYC}(G)$ of virtually cyclic subgroups of $G$. -/
def virtuallyCyclicSubgroupFamily (G : Type*) [Group G] : Set (Subgroup G) :=
  {H : Subgroup G | IsVirtuallyCyclicGroup H}

theorem virtuallyCyclicSubgroupFamily_def (G : Type*) [Group G] :
    virtuallyCyclicSubgroupFamily G = {H : Subgroup G | IsVirtuallyCyclicGroup H} := rfl

@[simp, grind =]
theorem mem_virtuallyCyclicSubgroupFamily_iff {G : Type*} [Group G] (H : Subgroup G) :
    H ∈ virtuallyCyclicSubgroupFamily G ↔ IsVirtuallyCyclicGroup H := Iff.rfl

/-- The family $\mathcal{VCYC}(G)$ is a subgroup family of every group $G$. -/
theorem isSubgroupFamily_virtuallyCyclic (G : Type*) [Group G] :
    IsSubgroupFamily (virtuallyCyclicSubgroupFamily G) := by
  refine ⟨⟨⊥, isVirtuallyCyclicGroup_of_finite (⊥ : Subgroup G)⟩,
    fun {H K} hH hKH ↦ hH.of_injective (Subgroup.inclusion_injective hKH),
    fun g {H} hH ↦ ?_⟩
  let e : Subgroup.map (MulAut.conj g).toMonoidHom H ≃* H :=
    ((MulAut.conj g).subgroupMap H).symm
  exact hH.of_injective (f := e.toMonoidHom) e.injective

/-- Every finite subgroup of $G$ belongs to $\mathcal{VCYC}(G)$. -/
theorem finiteSubgroupFamily_subset_virtuallyCyclicSubgroupFamily (G : Type*) [Group G] :
    finiteSubgroupFamily G ⊆ virtuallyCyclicSubgroupFamily G :=
  fun H hH ↦ @isVirtuallyCyclicGroup_of_finite H _ hH

/-- Every subgroup of `Multiplicative ℤ` belongs to $\mathcal{VCYC}(\mathbb{Z})$. -/
theorem virtuallyCyclicSubgroupFamily_multiplicative_int_eq_univ :
    virtuallyCyclicSubgroupFamily (Multiplicative ℤ) = Set.univ := by
  ext H
  simp only [mem_virtuallyCyclicSubgroupFamily_iff, Set.mem_univ, iff_true]
  have : IsCyclic (Multiplicative ℤ) :=
    ⟨Multiplicative.ofAdd 1, fun x ↦ ⟨Multiplicative.toAdd x,
      Multiplicative.toAdd.injective (by simp)⟩⟩
  have : IsCyclic H := Subgroup.isCyclic H
  exact isVirtuallyCyclicGroup_of_isCyclic H

/-- Non-tautology witness: $\{\top\}$ is not a subgroup family of `Multiplicative ℤ`. -/
theorem not_isSubgroupFamily_singleton_top_multiplicative_int :
    ¬ IsSubgroupFamily ({(⊤ : Subgroup (Multiplicative ℤ))} :
        Set (Subgroup (Multiplicative ℤ))) := fun h ↦ by
  have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ (⊥ : Subgroup (Multiplicative ℤ)) := by
    rw [show (⊥ : Subgroup (Multiplicative ℤ)) = ⊤ from h.bot_mem]; trivial
  have hzero : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem)
  omega

/-- Non-tautology witness: $\mathbb{Z} \times \mathbb{Z}$ is not virtually cyclic. -/
theorem not_isVirtuallyCyclicGroup_multiplicative_int_prod :
    ¬ IsVirtuallyCyclicGroup (Multiplicative (ℤ × ℤ)) := by
  rintro ⟨C, ⟨⟨g, hg⟩⟩, hC_fin⟩
  have : C.FiniteIndex := hC_fin
  have hmem (x : Multiplicative (ℤ × ℤ)) : ∃ d : ℤ, d ≠ 0 ∧ x ^ d ∈ C := by
    obtain ⟨m, n, hmn, hpow⟩ := Finite.exists_ne_map_eq_of_infinite
      fun k : ℕ ↦ (QuotientGroup.mk (x ^ k) : Multiplicative (ℤ × ℤ) ⧸ C)
    refine ⟨(m : ℤ) - (n : ℤ), sub_ne_zero.mpr (Nat.cast_injective.ne hmn), ?_⟩
    have hq := QuotientGroup.eq.mp hpow.symm
    rwa [zpow_sub, zpow_natCast, zpow_natCast, mul_comm]
  obtain ⟨d₁, hd₁, h₁⟩ := hmem (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
  obtain ⟨d₂, hd₂, h₂⟩ := hmem (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))
  obtain ⟨k₁, hk₁⟩ := hg ⟨_, h₁⟩; obtain ⟨k₂, hk₂⟩ := hg ⟨_, h₂⟩
  have e₁ := congrArg (fun x : C ↦ Multiplicative.toAdd x.1) hk₁
  have e₂ := congrArg (fun x : C ↦ Multiplicative.toAdd x.1) hk₂
  simp only [SubgroupClass.coe_zpow, toAdd_zpow, toAdd_ofAdd] at e₁ e₂
  have hk₁_ne : k₁ ≠ 0 := fun h0 ↦ hd₁ (by simpa [h0] using (Prod.ext_iff.mp e₁).1.symm)
  have hg₂ : (Multiplicative.toAdd (g : Multiplicative (ℤ × ℤ))).2 = 0 :=
    (mul_eq_zero.mp (by simpa [zsmul_eq_mul] using (Prod.ext_iff.mp e₁).2)).resolve_left hk₁_ne
  exact hd₂ (by simpa [hg₂, zsmul_eq_mul] using (Prod.ext_iff.mp e₂).2.symm)

private lemma pow_eq_one_of_torsionFree {V : Type*} [Group V] [IsMulTorsionFree V]
    {g : V} {n : ℕ} (hn : n ≠ 0) (hg : g ^ n = 1) : g = 1 :=
  (IsMulTorsionFree.zpow_eq_one_iff_left (Int.natCast_ne_zero.mpr hn)).mp (by exact_mod_cast hg)

private lemma mem_centralizer_of_commute_zpow {G : Type*} [Group G] {N : Subgroup G} {t s : G}
    (ht : ∀ x ∈ N, ∃ k : ℤ, t ^ k = x) (hst : Commute s t) :
    s ∈ Subgroup.centralizer (N : Set G) := fun x hx ↦
  let ⟨k, hk⟩ := ht x hx; hk ▸ (hst.zpow_right k).symm

/-- Every torsion-free virtually cyclic group is cyclic. -/
theorem isCyclic_of_isMulTorsionFree_isVirtuallyCyclic (V : Type*) [Group V] [IsMulTorsionFree V]
    (hV : IsVirtuallyCyclicGroup V) : IsCyclic V := by
  have : Group.IsVirtuallyCyclic V := (isVirtuallyCyclicGroup_iff_group_isVirtuallyCyclic V).mp hV
  obtain ⟨N, hNcyc, hNfi, hNnorm⟩ :=
    Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal V
  obtain ⟨t, ht⟩ := hNcyc.exists_zpow_surjective
  have htval : ∀ x ∈ N, ∃ k : ℤ, (t : V) ^ k = x := fun x hx ↦
    let ⟨k, hk⟩ := ht ⟨x, hx⟩; ⟨k, congrArg Subtype.val hk⟩
  by_cases ht1 : (t : V) = 1
  · refine ⟨1, fun v ↦ ⟨0, ?_⟩⟩
    have hNbot : N = ⊥ := le_bot_iff.mp fun x hx ↦ by
      obtain ⟨m, rfl⟩ := htval x hx; rw [ht1, one_zpow]; exact Subgroup.one_mem ⊥
    have : Finite (V ⧸ (⊥ : Subgroup V)) :=
      @Subgroup.finite_quotient_of_finiteIndex _ _ ⊥ (hNbot ▸ hNfi)
    have : Finite V := Finite.of_injective (QuotientGroup.mk' (⊥ : Subgroup V))
      ((MonoidHom.ker_eq_bot_iff _).mp (QuotientGroup.ker_mk' _))
    simp [pow_eq_one_of_torsionFree (Nat.ne_of_gt (orderOf_pos v)) (pow_orderOf_eq_one v)]
  · let K : Subgroup V := Subgroup.centralizer (N : Set V)
    have hNK : N ≤ K := fun n hn ↦ by
      obtain ⟨a, rfl⟩ := htval n hn
      exact mem_centralizer_of_commute_zpow htval ((Commute.refl (t : V)).zpow_left a)
    have : K.FiniteIndex := Subgroup.finiteIndex_of_le hNK
    have hNZK : N.subgroupOf K ≤ Subgroup.center K := fun x hx ↦
      Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (y.2 x.1 hx).symm
    have : (Subgroup.center K).FiniteIndex := Subgroup.finiteIndex_of_le hNZK
    have hKcomm : ∀ x y : K, x * y = y * x := fun x y ↦ by
      have hKinj : Function.Injective (MonoidHom.transferCenterPow K) := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        exact fun z hz ↦ Subtype.ext (pow_eq_one_of_torsionFree Subgroup.index_ne_zero_of_finite
          (congrArg (fun w : Subgroup.center K ↦ (w : V)) hz))
      refine hKinj ?_; rw [map_mul, map_mul]
      exact Subtype.ext ((Subgroup.mem_center_iff.mp (MonoidHom.transferCenterPow K y).2) _)
    let m : ℕ := (N.subgroupOf K).index
    let φ : K →* N :=
      { toFun := fun x ↦ ⟨(x : V) ^ m, (N.subgroupOf K).pow_index_mem x⟩
        map_one' := Subtype.ext (one_pow m)
        map_mul' := fun x y ↦ Subtype.ext (Commute.mul_pow (congrArg Subtype.val (hKcomm x y)) m) }
    have : IsCyclic K := isCyclic_of_injective φ <| by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      exact fun x hx ↦ Subtype.ext
        (pow_eq_one_of_torsionFree Subgroup.index_ne_zero_of_finite (congrArg Subtype.val hx))
    have hVK : K = ⊤ := eq_top_iff.mpr fun s _ ↦ by
      obtain ⟨a, ha⟩ := htval _ (hNnorm.conj_mem t.1 t.2 s)
      obtain ⟨b, hb⟩ := htval _ (by simpa using hNnorm.conj_mem t.1 t.2 s⁻¹)
      have hab : (t : V) ^ (a * b - 1) = 1 := by
        rw [zpow_sub, zpow_one, mul_comm a b, zpow_mul, hb]
        have hconj : (s⁻¹ * (t : V) * s) ^ a = s⁻¹ * (t : V) ^ a * s := by
          simpa using (map_zpow (MulAut.conj s⁻¹) (t : V) a).symm
        rw [hconj, ha]; group
      have hab1 : a * b = 1 := sub_eq_zero.mp <| by_contra fun hne ↦
        ht1 ((IsMulTorsionFree.zpow_eq_one_iff_left hne).mp hab)
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hab1 with rfl | rfl
      · refine mem_centralizer_of_commute_zpow htval ?_
        rw [Commute, SemiconjBy]
        calc s * (t : V) = (s * (t : V) * s⁻¹) * s := by group
          _ = (t : V) * s := by rw [← ha, zpow_one]
      · exfalso
        have hst : s * (t : V) * s⁻¹ = (t : V)⁻¹ := by simpa using ha.symm
        have hst2 : s * (t : V)⁻¹ * s⁻¹ = t := by
          calc s * (t : V)⁻¹ * s⁻¹ = (s * (t : V) * s⁻¹)⁻¹ := by group
            _ = t := by rw [hst, inv_inv]
        have hs2 : s ^ 2 ∈ K := mem_centralizer_of_commute_zpow htval <| by
          rw [Commute, SemiconjBy, sq]
          calc s * s * (t : V) = (s * (s * (t : V) * s⁻¹) * s⁻¹) * (s * s) := by group
            _ = (t : V) * (s * s) := by rw [hst, hst2]
        obtain ⟨c, htc⟩ := htval (φ ⟨s ^ 2, hs2⟩).1 (φ ⟨s ^ 2, hs2⟩).2
        have htc' : (t : V) ^ c = (s ^ 2) ^ m := htc
        have h2c : (t : V) ^ (c + c) = 1 := by
          have h1 : (t : V) ^ c = (t : V) ^ (-c) := by
            calc (t : V) ^ c = s * (s ^ 2) ^ m * s⁻¹ := by
                  rw [htc', ((Commute.pow_right (Commute.refl s) 2).pow_right m).eq]; group
              _ = s * (t : V) ^ c * s⁻¹ := by rw [← htc']
              _ = (s * (t : V) * s⁻¹) ^ c := map_zpow (MulAut.conj s) _ c
              _ = (t : V) ^ (-c) := by rw [hst, inv_zpow, zpow_neg]
          rw [zpow_add]; nth_rw 2 [h1]; rw [zpow_neg, mul_inv_cancel]
        have hc0 : c = 0 := by_contra fun _ ↦
          ht1 ((IsMulTorsionFree.zpow_eq_one_iff_left (by omega : c + c ≠ 0)).mp h2c)
        have hm0 : 2 * m ≠ 0 := mul_ne_zero (by decide) Subgroup.index_ne_zero_of_finite
        have hs1 : s = 1 := pow_eq_one_of_torsionFree hm0 (by rw [pow_mul, ← htc', hc0, zpow_zero])
        have h2t : (t : V) ^ (2 : ℕ) = 1 := by
          calc (t : V) ^ (2 : ℕ) = (t : V) * (s * (t : V) * s⁻¹) := by simp [sq, hs1]
            _ = 1 := by rw [hst, mul_inv_cancel]
        exact ht1 (pow_eq_one_of_torsionFree (by decide : 2 ≠ 0) h2t)
    exact isCyclic_of_surjective
      (Subgroup.topEquiv.toMonoidHom.comp (MulEquiv.subgroupCongr hVK).toMonoidHom)
      (Subgroup.topEquiv.surjective.comp (MulEquiv.subgroupCongr hVK).surjective)

/-- **Classification of torsion-free virtually cyclic groups**: every torsion-free virtually cyclic
group is isomorphic either to `PUnit` or to `Multiplicative ℤ`. -/
theorem isVirtuallyCyclicGroup_torsionFree_equiv {V : Type u} [Group V] [IsMulTorsionFree V]
    (hV : IsVirtuallyCyclicGroup V) :
    Nonempty (V ≃* PUnit.{v + 1}) ∨ Nonempty (V ≃* Multiplicative ℤ) := by
  obtain ⟨g, hg⟩ := (isCyclic_of_isMulTorsionFree_isVirtuallyCyclic V hV).exists_zpow_surjective
  by_cases hg1 : g = 1
  · have : Subsingleton V := ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := hg x; obtain ⟨b, rfl⟩ := hg y; simp [hg1]⟩
    exact Or.inl ⟨{ toFun := fun _ ↦ PUnit.unit
                    invFun := fun _ ↦ 1
                    left_inv := fun x ↦ Subsingleton.elim 1 x
                    right_inv := fun _ ↦ rfl
                    map_mul' := fun _ _ ↦ rfl }⟩
  · let ψ : Multiplicative ℤ →* V :=
      { toFun := fun n ↦ g ^ Multiplicative.toAdd n
        map_one' := zpow_zero g
        map_mul' := fun x y ↦ zpow_add g (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
    refine Or.inr ⟨(MulEquiv.ofBijective ψ ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩).symm⟩
    · apply Multiplicative.toAdd.injective
      refine sub_eq_zero.mp (by_contra fun hne ↦ hg1 ?_)
      have hz1 : g ^ (Multiplicative.toAdd x - Multiplicative.toAdd y) = 1 := by
        rw [zpow_sub, show g ^ Multiplicative.toAdd x = g ^ Multiplicative.toAdd y from hxy,
          mul_inv_cancel]
      exact (IsMulTorsionFree.zpow_eq_one_iff_left hne).mp hz1
    · obtain ⟨k, hk⟩ := hg v; exact ⟨Multiplicative.ofAdd k, hk⟩

end SubgroupFamilies

/-! ## Section 2: Classifying Spaces $E_{\mathcal{F}}(G)$ -/

section ClassifyingSpaces

/-- A topological $G$-space $E$ is a **classifying $G$-space** $E_{\mathcal{F}}(G)$ for a subgroup
family $\mathcal{F}$ if $E^H$ is contractible for $H \in \mathcal{F}$ and empty for
$H \notin \mathcal{F}$. -/
def IsClassifyingGSpace {G : Type*} [Group G] (ℱ : Set (Subgroup G)) (E : Type*)
    [TopologicalSpace E] [MulAction G E] : Prop :=
  (∀ H ∈ ℱ, ContractibleSpace (MulAction.fixedPoints H E)) ∧
    (∀ H : Subgroup G, H ∉ ℱ → IsEmpty (MulAction.fixedPoints H E))

@[simp, grind =]
theorem isClassifyingGSpace_iff {G : Type*} [Group G] (ℱ : Set (Subgroup G)) (E : Type*)
    [TopologicalSpace E] [MulAction G E] :
    IsClassifyingGSpace ℱ E ↔
      (∀ H ∈ ℱ, ContractibleSpace (MulAction.fixedPoints H E)) ∧
        (∀ H : Subgroup G, H ∉ ℱ → IsEmpty (MulAction.fixedPoints H E)) := Iff.rfl

/-- A topological $G$-space $E$ is a **closed-subgroup classifying $G$-space** for $\mathcal{F}$
if for every closed subgroup $H \le G$, $E^H$ is contractible when $H \in \mathcal{F}$ and empty
otherwise. -/
def IsClosedClassifyingGSpace {G : Type*} [Group G] [TopologicalSpace G] (ℱ : Set (Subgroup G))
    (E : Type*) [TopologicalSpace E] [MulAction G E] : Prop :=
  (∀ H : Subgroup G, IsClosed (H : Set G) → H ∈ ℱ →
    ContractibleSpace (MulAction.fixedPoints H E)) ∧
    (∀ H : Subgroup G, IsClosed (H : Set G) → H ∉ ℱ → IsEmpty (MulAction.fixedPoints H E))

@[simp, grind =]
theorem isClosedClassifyingGSpace_iff {G : Type*} [Group G] [TopologicalSpace G]
    (ℱ : Set (Subgroup G)) (E : Type*) [TopologicalSpace E] [MulAction G E] :
    IsClosedClassifyingGSpace ℱ E ↔
      (∀ H : Subgroup G, IsClosed (H : Set G) → H ∈ ℱ →
        ContractibleSpace (MulAction.fixedPoints H E)) ∧
        (∀ H : Subgroup G, IsClosed (H : Set G) → H ∉ ℱ →
          IsEmpty (MulAction.fixedPoints H E)) := Iff.rfl

/-- On a discrete group $G$, `IsClosedClassifyingGSpace` agrees with `IsClassifyingGSpace`. -/
theorem isClosedClassifyingGSpace_iff_isClassifyingGSpace {G : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (ℱ : Set (Subgroup G)) (E : Type*)
    [TopologicalSpace E] [MulAction G E] :
    IsClosedClassifyingGSpace ℱ E ↔ IsClassifyingGSpace ℱ E :=
  ⟨fun h ↦ ⟨fun H hH ↦ h.1 H (isClosed_discrete _) hH,
    fun H hH ↦ h.2 H (isClosed_discrete _) hH⟩,
    fun h ↦ ⟨fun H _ hH ↦ h.1 H hH, fun H _ hH ↦ h.2 H hH⟩⟩

/-- A topological $G$-space $E$ is a **classifying space for proper actions** ($\underline{E}G$)
if the action of $G$ on $E$ is proper (`ProperSMul G E`) and for every closed subgroup $H \le G$,
$E^H$ is contractible when $H$ is compact and empty otherwise. -/
def IsProperClassifyingGSpace (G E : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace E]
    [MulAction G E] : Prop :=
  ProperSMul G E ∧ IsClosedClassifyingGSpace (compactSubgroupFamily G) E

@[simp, grind =]
theorem isProperClassifyingGSpace_iff (G E : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [MulAction G E] :
    IsProperClassifyingGSpace G E ↔
      ProperSMul G E ∧ IsClosedClassifyingGSpace (compactSubgroupFamily G) E := Iff.rfl

/-- On a discrete group $G$, $\underline{E}G$ coincides with a proper $G$-space satisfying
`IsClassifyingGSpace` for $\mathcal{FIN}(G)$. -/
theorem isProperClassifyingGSpace_iff_finiteSubgroupFamily (G E : Type*) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace E] [MulAction G E] :
    IsProperClassifyingGSpace G E ↔
      ProperSMul G E ∧ IsClassifyingGSpace (finiteSubgroupFamily G) E := by
  rw [isProperClassifyingGSpace_iff, isClosedClassifyingGSpace_iff_isClassifyingGSpace,
    compactSubgroupFamily_eq_finiteSubgroupFamily]

/-- On a torsion-free discrete group $G$, $\underline{E}G$ coincides with a proper $G$-space
satisfying $EG = E_{\{\bot\}}(G)$. -/
theorem isProperClassifyingGSpace_iff_trivialSubgroupFamily (G E : Type*) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [IsMulTorsionFree G] [TopologicalSpace E]
    [MulAction G E] :
    IsProperClassifyingGSpace G E ↔
      ProperSMul G E ∧ IsClassifyingGSpace (trivialSubgroupFamily G) E := by
  rw [isProperClassifyingGSpace_iff_finiteSubgroupFamily,
    finiteSubgroupFamily_eq_trivialSubgroupFamily_of_isMulTorsionFree]

/-- A topological $G$-space $E$ is a **classifying space for virtually cyclic subgroups**
$E_{\mathcal{VCYC}}(G)$ if it satisfies `IsClassifyingGSpace (virtuallyCyclicSubgroupFamily G) E`.
-/
def IsVirtuallyCyclicClassifyingGSpace (G E : Type*) [Group G] [TopologicalSpace E]
    [MulAction G E] : Prop :=
  IsClassifyingGSpace (virtuallyCyclicSubgroupFamily G) E

@[simp, grind =]
theorem isVirtuallyCyclicClassifyingGSpace_iff (G E : Type*) [Group G] [TopologicalSpace E]
    [MulAction G E] :
    IsVirtuallyCyclicClassifyingGSpace G E ↔
      IsClassifyingGSpace (virtuallyCyclicSubgroupFamily G) E := Iff.rfl

/-- Trivial action of any group $G$ on `PUnit`. -/
@[instance_reducible]
def punitTrivialMulAction (G : Type*) [Group G] : MulAction G PUnit.{v + 1} where
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **Compact-group base case**: for any compact topological group $G$, `PUnit` is
$\underline{E}G$. -/
theorem isProperClassifyingGSpace_punit_of_compactSpace (G : Type*) [Group G]
    [TopologicalSpace G] [CompactSpace G] :
    @IsProperClassifyingGSpace G PUnit.{v + 1} _ _ _ (punitTrivialMulAction G) := by
  let _ : MulAction G PUnit.{v + 1} := punitTrivialMulAction G
  refine ⟨⟨(continuous_const.prodMk continuous_snd).isProperMap⟩,
    fun H _ _ ↦ ?_, fun H hcl hnot ↦ (hnot ⟨hcl, hcl.isCompact⟩).elim⟩
  have : Nonempty (MulAction.fixedPoints H PUnit.{v + 1}) := ⟨⟨PUnit.unit, fun _ ↦ rfl⟩⟩
  infer_instance

/-- **Infinite cyclic base case**: $\mathbb{R}$ with integer translations is
$\underline{E}\mathbb{Z}$. -/
theorem isProperClassifyingGSpace_real_int :
    @IsProperClassifyingGSpace (Multiplicative ℤ) ℝ _ _ _ intTranslationMulAction := by
  let _ : MulAction (Multiplicative ℤ) ℝ := intTranslationMulAction
  have hsmul (g : Multiplicative ℤ) (r : ℝ) : g • r = ((Multiplicative.toAdd g : ℤ) : ℝ) + r :=
    intTranslationMulAction_smul g r
  rw [isProperClassifyingGSpace_iff_trivialSubgroupFamily, isClassifyingGSpace_iff]
  have hconst : ContinuousConstSMul (Multiplicative ℤ) ℝ := instContinuousConstSMulIntTranslation
  have hpd : ProperlyDiscontinuousSMul (Multiplicative ℤ) ℝ := ⟨fun {K L} hK hL ↦ by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨s, hs⟩ := hL.isBounded.subset_closedBall 0
    refine (Set.Finite.subset ((Set.finite_Icc (⌈-(r + s)⌉ : ℤ) ⌊r + s⌋).preimage
      Multiplicative.toAdd.injective.injOn) fun n ⟨y, ⟨x, hxK, hnx⟩, hyL⟩ ↦ ?_)
    have hx : |x| ≤ r := by simpa [Metric.mem_closedBall, Real.dist_eq] using hr hxK
    have hy : |y| ≤ s := by simpa [Metric.mem_closedBall, Real.dist_eq] using hs hyL
    have hxy : y = ((Multiplicative.toAdd n : ℤ) : ℝ) + x := by
      simpa [hsmul] using hnx.symm
    have hnb : |((Multiplicative.toAdd n : ℤ) : ℝ)| ≤ r + s := by
      rw [show ((Multiplicative.toAdd n : ℤ) : ℝ) = y - x by linarith]
      exact (abs_sub y x).trans (by linarith [abs_nonneg x, abs_nonneg y])
    have ⟨hlo, hhi⟩ := abs_le.mp hnb
    exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩⟩
  refine ⟨properlyDiscontinuousSMul_iff_properSMul.mp hpd, fun H hH ↦ ?_, fun H hH ↦ ?_⟩
  · rw [mem_trivialSubgroupFamily_iff] at hH; subst hH
    let e : MulAction.fixedPoints (⊥ : Subgroup (Multiplicative ℤ)) ℝ ≃ₜ ℝ :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, fun ⟨g, hg⟩ ↦ by rw [Subgroup.mem_bot] at hg; subst hg; simp⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    exact e.toHomotopyEquiv.contractibleSpace_iff.mpr inferInstance
  · rw [mem_trivialSubgroupFamily_iff] at hH
    refine ⟨fun ⟨x, hx⟩ ↦ hH ?_⟩
    ext g; simp only [Subgroup.mem_bot]
    refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ H.one_mem⟩
    have hfix : ((Multiplicative.toAdd g : ℤ) : ℝ) + x = x := by
      simpa [Subgroup.smul_def, hsmul] using hx ⟨g, hg⟩
    exact Multiplicative.toAdd.injective
      (by exact_mod_cast (by linarith : ((Multiplicative.toAdd g : ℤ) : ℝ) = 0))

/-- **Separation witness**: $\mathbb{R}$ with integer translations is *not*
$E_{\mathcal{VCYC}}(\mathbb{Z})$. -/
theorem not_isVirtuallyCyclicClassifyingGSpace_real_int :
    ¬ @IsVirtuallyCyclicClassifyingGSpace (Multiplicative ℤ) ℝ _ _ intTranslationMulAction := by
  let _ : MulAction (Multiplicative ℤ) ℝ := intTranslationMulAction
  have hsmul (g : Multiplicative ℤ) (r : ℝ) : g • r = ((Multiplicative.toAdd g : ℤ) : ℝ) + r :=
    intTranslationMulAction_smul g r
  intro h
  have htop : (⊤ : Subgroup (Multiplicative ℤ)) ∈
      virtuallyCyclicSubgroupFamily (Multiplicative ℤ) := by
    rw [virtuallyCyclicSubgroupFamily_multiplicative_int_eq_univ]; trivial
  have : ContractibleSpace (MulAction.fixedPoints (⊤ : Subgroup (Multiplicative ℤ)) ℝ) :=
    h.1 ⊤ htop
  obtain ⟨x, hx⟩ :=
    (inferInstance : Nonempty (MulAction.fixedPoints (⊤ : Subgroup (Multiplicative ℤ)) ℝ))
  have hfix : ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) : ℤ) : ℝ) + x = x := by
    simpa [Subgroup.smul_def, hsmul] using
      hx ⟨Multiplicative.ofAdd (1 : ℤ), Subgroup.mem_top _⟩
  simp only [toAdd_ofAdd, Int.cast_one] at hfix
  linarith

end ClassifyingSpaces

/-! ## Section 3: Canonical Group Classes for Baum--Connes and Farrell--Jones -/

section GroupClasses

/-- A topological group $G$ is **a-T-menable** if it admits a continuous, metrically proper affine
isometric action $(g, v) \mapsto \pi(g)v + b(g)$ on a separable real Hilbert space. -/
def IsATMenablyProper (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (_ : TopologicalSpace.SeparableSpace H) (π : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H),
    Continuous (fun p : G × H ↦ π p.1 p.2 + b p.1) ∧
      (∀ g k : G, b (g * k) = π g (b k) + b g) ∧
      ∀ R : ℝ, IsCompact {g : G | ‖b g‖ ≤ R}

@[grind =]
theorem isATMenablyProper_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsATMenablyProper G ↔
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (_ : TopologicalSpace.SeparableSpace H) (π : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H),
        Continuous (fun p : G × H ↦ π p.1 p.2 + b p.1) ∧
          (∀ g k : G, b (g * k) = π g (b k) + b g) ∧
          ∀ R : ℝ, IsCompact {g : G | ‖b g‖ ≤ R} := Iff.rfl

/-- Every compact topological group is a-T-menable. -/
theorem isATMenablyProper_of_compactSpace (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] : IsATMenablyProper G := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    { toFun := fun _ ↦ LinearIsometryEquiv.refl ℝ ℝ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl },
    fun _ ↦ 0, continuous_snd.add continuous_const, fun _ _ ↦ by simp, fun R ↦ ?_⟩
  by_cases hR : 0 ≤ R
  · have heq : {g : G | ‖(0 : ℝ)‖ ≤ R} = Set.univ := by ext g; simp [hR]
    rw [heq]; exact isCompact_univ
  · have heq : {g : G | ‖(0 : ℝ)‖ ≤ R} = ∅ := by ext g; simp [hR]
    rw [heq]; exact isCompact_empty

/-- The infinite cyclic group `Multiplicative ℤ` is a-T-menable via translations on $\mathbb{R}$.
-/
theorem isATMenablyProper_multiplicative_int : IsATMenablyProper (Multiplicative ℤ) := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    { toFun := fun _ ↦ LinearIsometryEquiv.refl ℝ ℝ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl },
    fun g ↦ ((Multiplicative.toAdd g : ℤ) : ℝ),
    continuous_snd.add (continuous_of_discreteTopology.comp continuous_fst),
    fun g k ↦ by
      change ((Multiplicative.toAdd (g * k) : ℤ) : ℝ) =
        ((Multiplicative.toAdd k : ℤ) : ℝ) + ((Multiplicative.toAdd g : ℤ) : ℝ)
      simp [add_comm],
    fun R ↦ Set.Finite.isCompact ?_⟩
  let N : ℤ := ⌈max R 0⌉₊
  refine ((Finset.Icc (-N) N).finite_toSet.image Multiplicative.ofAdd).subset fun g hg ↦ ?_
  refine ⟨Multiplicative.toAdd g, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ?_), ofAdd_toAdd g⟩
  have hg' : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ R := by simpa [Real.norm_eq_abs] using hg
  have habs : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ (N : ℝ) :=
    (hg'.trans (le_max_left R 0)).trans (by exact_mod_cast Nat.le_ceil _)
  rw [abs_le] at habs
  exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

private lemma not_finiteDimensional_ell2_real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ),
      (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := fun s f i ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih,
        Finset.sum_insert ha]
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) :=
    linearIndependent_iff'.mpr fun s c hc i hi ↦ by
      classical
      have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f i) hc
      rw [hsum, lp.coeFn_zero, Pi.zero_apply] at h0
      simpa [lp.single_apply, Pi.single_apply, hi] using h0
  exact Infinite.not_finite hli.finite

/-- Non-tautology witness: the non-locally-compact Hilbert group
`Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)` is not a-T-menable. -/
theorem not_isATMenablyProper_multiplicative_ell2_real :
    ¬ IsATMenablyProper (Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rintro ⟨H, _, _, _, _, π, b, hcont, hcoc, hcomp⟩
  have hb1 : b 1 = 0 := by
    have h := hcoc 1 1; rw [mul_one, map_one] at h; exact add_eq_right.mp h.symm
  have hbc : Continuous (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖b (Multiplicative.ofAdd x)‖) := by
    have hc0 : Continuous (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        π (Multiplicative.ofAdd x) 0 + b (Multiplicative.ofAdd x)) :=
      hcont.comp (Continuous.prodMk continuous_id (continuous_const (y := (0 : H))))
    exact continuous_norm.comp (by simpa [map_zero] using hc0)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hbc (continuous_const (y := (1 : ℝ)))) 0 (by simp [hb1])
  have hcball : IsCompact (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) (r / 2)) :=
    IsCompact.of_isClosed_subset (hcomp 1) Metric.isClosed_closedBall fun x hx ↦
      le_of_lt (hsub (Metric.mem_ball.mpr
        (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hr))))
  exact not_finiteDimensional_ell2_real
    (FiniteDimensional.of_isCompact_closedBall ℝ (half_pos hr) hcball)

/-- A group $G$ is **word-hyperbolic** if it is finitely generated and admits a finite symmetric
generating set $S$ containing $1$ whose Cayley word metric satisfies `Metric.IsGromovHyperbolic`.
-/
def IsWordHyperbolicGroup (G : Type*) [Group G] : Prop :=
  Group.FG G ∧
    ∃ (S : Set G) (hS : Group.IsFiniteSymmGenSet S),
      @Metric.IsGromovHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace

@[grind =]
theorem isWordHyperbolicGroup_iff (G : Type*) [Group G] :
    IsWordHyperbolicGroup G ↔
      Group.FG G ∧
        ∃ (S : Set G) (hS : Group.IsFiniteSymmGenSet S),
          @Metric.IsGromovHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace := Iff.rfl

/-- Every finite group is word-hyperbolic. -/
theorem isWordHyperbolicGroup_of_finite (G : Type*) [Group G] [Finite G] :
    IsWordHyperbolicGroup G := by
  have hS : Group.IsFiniteSymmGenSet (Set.univ : Set G) :=
    ⟨Set.finite_univ, Set.mem_univ 1, by ext x; simp, by simp⟩
  refine ⟨hS.fg, Set.univ, hS, ?_⟩
  let _ : MetricSpace G := hS.wordMetricSpace
  have hle : ∀ x y : G, dist x y ≤ 1 := fun x y ↦ by
    change (Group.cayleyWordDist (Set.univ : Set G) x y : ℝ) ≤ 1
    exact_mod_cast Group.cayleyWordLength_le_of_mem (n := 1)
      (by rw [Group.cayleyBall_one]; trivial)
  refine ((Metric.isGromovHyperbolicWith_iff_four_point (δ := 1) (X := G)).mpr
    ⟨zero_le_one, fun x y z w ↦ ?_⟩).isGromovHyperbolic
  have hmax : 0 ≤ max (dist x z + dist y w) (dist x w + dist y z) :=
    le_max_of_le_left (add_nonneg dist_nonneg dist_nonneg)
  linarith [hle x y, hle z w]

private lemma mem_cayleyBall_intSymmGenSet_iff (n : ℕ) (x : Multiplicative ℤ) :
    x ∈ Group.cayleyBall Group.intSymmGenSet n ↔ (Multiplicative.toAdd x).natAbs ≤ n := by
  induction n generalizing x with
  | zero =>
    rw [Group.cayleyBall_zero, Set.mem_singleton_iff, Nat.le_zero, Int.natAbs_eq_zero]
    exact ⟨fun h ↦ by simp [h], fun h ↦ Multiplicative.toAdd.injective (by simpa using h)⟩
  | succ n ih =>
    rw [Group.cayleyBall_succ]
    constructor
    · rintro ⟨a, ha, s, hs, rfl⟩
      have ha' := (ih a).mp ha
      rw [Group.mem_intSymmGenSet_iff] at hs
      rcases hs with rfl | rfl | rfl <;>
        simp only [toAdd_mul, toAdd_ofAdd, toAdd_one, add_zero] <;> omega
    · intro hx
      let k : ℤ := Multiplicative.toAdd x
      have hk : k.natAbs ≤ n + 1 := hx
      by_cases hkn : k.natAbs ≤ n
      · exact ⟨x, (ih x).mpr hkn, 1, Group.one_mem_intSymmGenSet, mul_one x⟩
      · rcases le_or_gt 0 k with hpos | hneg
        · refine ⟨Multiplicative.ofAdd (k - 1), (ih _).mpr (by simp only [toAdd_ofAdd]; omega),
            Multiplicative.ofAdd 1, Group.mem_intSymmGenSet_iff.mpr (Or.inl rfl),
            Multiplicative.toAdd.injective (by simp [k])⟩
        · refine ⟨Multiplicative.ofAdd (k + 1), (ih _).mpr (by simp only [toAdd_ofAdd]; omega),
            (Multiplicative.ofAdd (1 : ℤ))⁻¹,
            Group.mem_intSymmGenSet_iff.mpr (Or.inr (Or.inl rfl)),
            Multiplicative.toAdd.injective (by simp [k])⟩

/-- The infinite cyclic group `Multiplicative ℤ` is word-hyperbolic: its standard Cayley word
metric embeds isometrically into the $0$-hyperbolic real line $\mathbb{R}$. -/
theorem isWordHyperbolicGroup_multiplicative_int : IsWordHyperbolicGroup (Multiplicative ℤ) := by
  have hS := Group.isFiniteSymmGenSet_intSymmGenSet
  refine ⟨hS.fg, Group.intSymmGenSet, hS, ?_⟩
  have hlen : ∀ x : Multiplicative ℤ,
      Group.cayleyWordLength Group.intSymmGenSet x = (Multiplicative.toAdd x).natAbs := fun x ↦
    le_antisymm
      (Group.cayleyWordLength_le_of_mem ((mem_cayleyBall_intSymmGenSet_iff _ x).mpr le_rfl))
      ((mem_cayleyBall_intSymmGenSet_iff _ x).mp (hS.mem_cayleyBall_cayleyWordLength x))
  have hisom : @Isometry (Multiplicative ℤ) ℝ hS.wordMetricSpace.toPseudoEMetricSpace _
      (fun x : Multiplicative ℤ ↦ ((Multiplicative.toAdd x : ℤ) : ℝ)) := by
    rw [@isometry_iff_dist_eq (Multiplicative ℤ) ℝ hS.wordMetricSpace.toPseudoMetricSpace _]
    intro x y
    change |((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)| =
      (Group.cayleyWordDist Group.intSymmGenSet x y : ℝ)
    symm
    rw [Group.cayleyWordDist_def, hlen, toAdd_mul, toAdd_inv]
    have hcast : (((-Multiplicative.toAdd x + Multiplicative.toAdd y).natAbs : ℕ) : ℝ) =
        |(-((Multiplicative.toAdd x : ℤ) : ℝ) + ((Multiplicative.toAdd y : ℤ) : ℝ))| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
    rw [hcast, show -((Multiplicative.toAdd x : ℤ) : ℝ) + ((Multiplicative.toAdd y : ℤ) : ℝ) =
      -(((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)) by ring, abs_neg]
  exact @Isometry.isGromovHyperbolic (Multiplicative ℤ) ℝ hS.wordMetricSpace.toPseudoMetricSpace
    _ _ _ hisom

/-- Non-tautology witness: `Multiplicative ℚ` is not finitely generated, hence not
word-hyperbolic. -/
theorem not_isWordHyperbolicGroup_multiplicative_rat :
    ¬ IsWordHyperbolicGroup (Multiplicative ℚ) := by
  rintro ⟨hfg, -⟩
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hfg
  let D : ℕ := ∏ x ∈ S, (Multiplicative.toAdd x).den
  have hDpos : 0 < D := Finset.prod_pos fun x _ ↦ (Multiplicative.toAdd x).pos
  have hDint : ∀ x ∈ (S : Set (Multiplicative ℚ)),
      ∃ m : ℤ, Multiplicative.toAdd x * (D : ℚ) = (m : ℚ) := fun x hx ↦ by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem
      (fun y : Multiplicative ℚ ↦ (Multiplicative.toAdd y).den) (Finset.mem_coe.mp hx)
    refine ⟨(Multiplicative.toAdd x).num * (c : ℤ), ?_⟩
    have hden : ((Multiplicative.toAdd x).den : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Multiplicative.toAdd x).pos.ne'
    dsimp only [D]
    rw [hc, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    nth_rw 1 [← (Multiplicative.toAdd x).num_div_den]; field_simp
  let H : Subgroup (Multiplicative ℚ) :=
    { carrier := {x | ∃ m : ℤ, Multiplicative.toAdd x * (D : ℚ) = (m : ℚ)}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by rintro a b ⟨m₁, h₁⟩ ⟨m₂, h₂⟩; exact ⟨m₁ + m₂, by simp [add_mul, h₁, h₂]⟩
      inv_mem' := by rintro a ⟨m, hm⟩; exact ⟨-m, by simp [hm]⟩ }
  have htop : (⊤ : Subgroup (Multiplicative ℚ)) ≤ H := by
    rw [← hS]; exact (Subgroup.closure_le H).mpr hDint
  rcases htop (Subgroup.mem_top (Multiplicative.ofAdd (1 / (2 * (D : ℚ))))) with ⟨m, hm⟩
  simp only [toAdd_ofAdd] at hm
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have h2m : (2 : ℤ) * m = 1 := by
    exact_mod_cast (by linarith [show (1 / (2 * (D : ℚ))) * (D : ℚ) = 1 / 2 by field_simp] :
      (2 : ℚ) * (m : ℚ) = 1)
  omega

/-- A group $G$ is a **$\mathrm{CAT}(0)$ group** if there exists a nonempty proper metric space
$X$ satisfying `TauCeti.IsCATZeroSpace X` with a properly discontinuous, cocompact, isometric
action of $G$. -/
def IsCATZeroGroup (G : Type*) [Group G] : Prop :=
  ∃ (X : Type) (_ : Nonempty X) (_ : MetricSpace X) (_ : ProperSpace X) (_ : IsCATZeroSpace X)
    (_ : MulAction G X) (_ : IsIsometricSMul G X) (_ : ProperlyDiscontinuousSMul G X),
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, g • x ∈ K

@[grind =]
theorem isCATZeroGroup_iff (G : Type*) [Group G] :
    IsCATZeroGroup G ↔
      ∃ (X : Type) (_ : Nonempty X) (_ : MetricSpace X) (_ : ProperSpace X) (_ : IsCATZeroSpace X)
        (_ : MulAction G X) (_ : IsIsometricSMul G X) (_ : ProperlyDiscontinuousSMul G X),
        ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, g • x ∈ K := Iff.rfl

/-- Every $\mathrm{CAT}(0)$ group is countable. -/
theorem IsCATZeroGroup.countable {G : Type*} [Group G] (hG : IsCATZeroGroup G) : Countable G := by
  rcases hG with ⟨X, ⟨x₀⟩, _, _, _, _, _, hpd, -⟩
  have huniv : (Set.univ : Set G) =
      ⋃ n : ℕ, {g : G | ((g • ·) '' ({x₀} : Set X) ∩ Metric.closedBall x₀ n).Nonempty} := by
    ext g
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Set.image_singleton,
      Set.singleton_inter_nonempty, Metric.mem_closedBall, true_iff]
    exact ⟨⌈dist (g • x₀) x₀⌉₊, Nat.le_ceil _⟩
  exact Set.countable_univ_iff.mp <| huniv ▸ Set.countable_iUnion fun n ↦
    (hpd.finite_disjoint_inter_image isCompact_singleton (isCompact_closedBall x₀ n)).countable

/-- Every finite group is a $\mathrm{CAT}(0)$ group. -/
theorem isCATZeroGroup_of_finite (G : Type*) [Group G] [Finite G] : IsCATZeroGroup G := by
  let X := EuclideanSpace ℝ (Fin 0)
  let act : MulAction G X :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  refine ⟨X, ⟨0⟩, inferInstance, inferInstance, inferInstance, act, ⟨fun _ ↦ isometry_id⟩,
    ⟨fun _ _ ↦ Set.toFinite _⟩, {0}, isCompact_singleton,
    fun x ↦ ⟨1, by simp [Subsingleton.elim x 0]⟩⟩

/-- The infinite cyclic group `Multiplicative ℤ` is a $\mathrm{CAT}(0)$ group via integer
translations on $\mathbb{R}$. -/
theorem isCATZeroGroup_multiplicative_int : IsCATZeroGroup (Multiplicative ℤ) := by
  let _ : MulAction (Multiplicative ℤ) ℝ := intTranslationMulAction
  have hsmul (g : Multiplicative ℤ) (r : ℝ) : g • r = ((Multiplicative.toAdd g : ℤ) : ℝ) + r :=
    intTranslationMulAction_smul g r
  let hisom : IsIsometricSMul (Multiplicative ℤ) ℝ :=
    ⟨fun g ↦ by simpa [funext (hsmul g)] using
      isometry_add_left ((Multiplicative.toAdd g : ℤ) : ℝ)⟩
  let hpd : ProperlyDiscontinuousSMul (Multiplicative ℤ) ℝ :=
    ⟨fun {K L} hK hL ↦ by
      obtain ⟨M₁, hM₁⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
      obtain ⟨M₂, hM₂⟩ := hL.isBounded.subset_closedBall (0 : ℝ)
      let N : ℤ := ⌈max (M₁ + M₂) 0⌉₊
      refine ((Finset.Icc (-N) N).finite_toSet.image Multiplicative.ofAdd).subset ?_
      rintro g ⟨y, ⟨x, hx, rfl⟩, hy⟩
      refine ⟨Multiplicative.toAdd g, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ?_), ofAdd_toAdd g⟩
      have hx' : |x| ≤ M₁ := by simpa [Real.dist_eq] using hM₁ hx
      have hy' : |((Multiplicative.toAdd g : ℤ) : ℝ) + x| ≤ M₂ := by
        simpa [Metric.mem_closedBall, Real.dist_eq, hsmul] using hM₂ hy
      have htri := abs_sub_le (((Multiplicative.toAdd g : ℤ) : ℝ) + x) 0 x
      simp only [sub_zero, zero_sub, abs_neg, add_sub_cancel_right] at htri
      have hle : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ (N : ℝ) :=
        ((by linarith : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ M₁ + M₂).trans
          (le_max_left _ 0)).trans (by exact_mod_cast Nat.le_ceil _)
      rw [abs_le] at hle
      exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩⟩
  refine ⟨ℝ, ⟨0⟩, inferInstance, inferInstance, inferInstance, intTranslationMulAction, hisom, hpd,
    Set.Icc (0 : ℝ) 1, isCompact_Icc, fun x ↦ ⟨Multiplicative.ofAdd (-⌊x⌋), ?_⟩⟩
  rw [hsmul]
  simp only [toAdd_ofAdd, Int.cast_neg]
  exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩

/-- Non-tautology witness: the uncountable group `Multiplicative ℝ` is not a $\mathrm{CAT}(0)$
group. -/
theorem not_isCATZeroGroup_multiplicative_real : ¬ IsCATZeroGroup (Multiplicative ℝ) := fun h ↦
  Cardinal.not_countable_real (Set.countable_univ_iff.mpr h.countable)

/-- A topological group $G$ is an **almost-connected real Lie group** if it is a second-countable
Hausdorff topological group with finitely many connected components carrying a smooth real
Lie group structure modelled on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`). -/
def IsAlmostConnectedRealLieGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧ SecondCountableTopology G ∧
    Finite (ConnectedComponents G) ∧
    ∃ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G),
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G ∧
        LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G

@[grind =]
theorem isAlmostConnectedRealLieGroup_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsAlmostConnectedRealLieGroup G ↔
      IsTopologicalGroup G ∧ T2Space G ∧ SecondCountableTopology G ∧
        Finite (ConnectedComponents G) ∧
        ∃ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G),
          IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G ∧
            LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G := Iff.rfl

/-- Positive `[Nontrivial]` witness: `Multiplicative ℝ` is a $1$-dimensional connected real Lie
group. -/
theorem isAlmostConnectedRealLieGroup_multiplicative_real :
    IsAlmostConnectedRealLieGroup (Multiplicative ℝ) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let e : Multiplicative ℝ ≃ₜ E :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Multiplicative.toAdd x)
      invFun := fun v ↦ Multiplicative.ofAdd (v 0)
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i; rfl
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
      continuous_invFun := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
  let _ : ChartedSpace E (Multiplicative ℝ) :=
    { atlas := {e.toOpenPartialHomeomorph}, chartAt := fun _ ↦ e.toOpenPartialHomeomorph
      mem_chart_source := fun _ ↦ trivial, chart_mem_atlas := fun _ ↦ Set.mem_singleton _ }
  have _ : HasGroupoid (Multiplicative ℝ) (contDiffGroupoid ∞ 𝓘(ℝ, E)) :=
    ⟨fun {f g} hf hg ↦ by
      rw [Set.mem_singleton_iff.mp hf, Set.mem_singleton_iff.mp hg]
      simpa [OpenPartialHomeomorph.symm_trans_self] using (contDiffGroupoid ∞ 𝓘(ℝ, E)).id_mem⟩
  have _ : IsManifold 𝓘(ℝ, E) ∞ (Multiplicative ℝ) := ⟨⟩
  have hmul : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : Multiplicative ℝ × Multiplicative ℝ ↦ p.1 * p.2) := by
    rw [contMDiff_iff]; refine ⟨continuous_mul, fun _ _ ↦ ?_⟩
    change ContDiffOn ℝ ∞ (fun x : E × E ↦ e (e.symm x.1 * e.symm x.2)) _
    rw [show (fun x : E × E ↦ e (e.symm x.1 * e.symm x.2)) = fun x ↦ x.1 + x.2 by
      ext ⟨x, y⟩ i; fin_cases i; rfl]
    exact (contDiff_fst.add contDiff_snd).contDiffOn
  have hinv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : Multiplicative ℝ ↦ x⁻¹) := by
    rw [contMDiff_iff]; refine ⟨continuous_inv, fun _ _ ↦ ?_⟩
    change ContDiffOn ℝ ∞ (fun v : E ↦ e ((e.symm v)⁻¹)) _
    rw [show (fun v : E ↦ e ((e.symm v)⁻¹)) = fun v ↦ -v by ext v i; fin_cases i; rfl]
    exact contDiff_neg.contDiffOn
  have _ : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
  have _ : ContMDiffMul 𝓘(ℝ, E) ∞ (Multiplicative ℝ) := ⟨hmul⟩
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, 1, inferInstance,
    inferInstance, ⟨hinv⟩⟩

/-- Non-tautology witness: discrete `Multiplicative ℤ` has infinitely many connected components,
hence is not an almost-connected real Lie group. -/
theorem not_isAlmostConnectedRealLieGroup_multiplicative_int :
    ¬ IsAlmostConnectedRealLieGroup (Multiplicative ℤ) := by
  rintro ⟨_, _, _, hfin, -⟩
  have hinf : Infinite (ConnectedComponents (Multiplicative ℤ)) :=
    Infinite.of_injective ConnectedComponents.mk fun x y hxy ↦ by
      have hmem : x ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'.mp hxy
      rwa [connectedComponent_eq_singleton] at hmem
  exact not_finite (ConnectedComponents (Multiplicative ℤ))

/-- Zero locus in `GL_n(K)` of a set of polynomials over `F` in the entries of `A` and `A⁻¹`. -/
def glZeroLocus {F K : Type} [CommSemiring F] [CommRing K] [Algebra F K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n × Fin n × Bool) F)) :
    Set (Matrix.GeneralLinearGroup (Fin n) K) :=
  { A | ∀ p ∈ S, MvPolynomial.eval
      (fun idx : Fin n × Fin n × Bool ↦
        if idx.2.2 then (↑A⁻¹ : Matrix (Fin n) (Fin n) K) idx.1 idx.2.1
        else (A : Matrix (Fin n) (Fin n) K) idx.1 idx.2.1)
      (MvPolynomial.map (algebraMap F K) p) = 0 }

/-- **Trivial geometric unipotent radical** for the algebraic subgroup cut out by `S` in `GL_n`:
over every algebraically closed extension `K / F`, `glZeroLocus S` is a subgroup of `GL_n(K)`
having no normal unipotent subgroup (`(u - 1)^n = 0`) that contains a nonconstant polynomial
1-parameter additive subgroup `φ : (K, +) → U`. -/
def HasTrivialGeometricUnipotentRadical {F : Type} [Field F] {n : ℕ}
    (S : Set (MvPolynomial (Fin n × Fin n × Bool) F)) : Prop :=
  ∀ (K : Type) [Field K] [Algebra F K] [IsAlgClosed K],
    let G_K : Set (Matrix.GeneralLinearGroup (Fin n) K) := glZeroLocus S
    (1 ∈ G_K ∧ (∀ A ∈ G_K, ∀ B ∈ G_K, A * B ∈ G_K) ∧ (∀ A ∈ G_K, A⁻¹ ∈ G_K)) ∧
      ¬ ∃ (U : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)),
          (∀ u ∈ U, u ∈ G_K) ∧ (∀ g ∈ G_K, ∀ u ∈ U, g * u * g⁻¹ ∈ U) ∧
          (∀ u ∈ U, ((u : Matrix (Fin n) (Fin n) K) - 1) ^ n = 0) ∧
          ∃ φ : Multiplicative K →* Matrix.GeneralLinearGroup (Fin n) K,
            (∀ t : K, φ (Multiplicative.ofAdd t) ∈ U) ∧
            (∀ i j : Fin n, ∃ q : Polynomial K, ∀ t : K,
              (φ (Multiplicative.ofAdd t) : Matrix (Fin n) (Fin n) K) i j = q.eval t) ∧
            φ (Multiplicative.ofAdd 1) ≠ 1

/-- A topological group $G$ is a **reductive local-field linear group** if there exist a
characteristic-$0$ local field $F$, a degree $n \in \mathbb{N}$, a closed topological group
embedding $j : G \hookrightarrow \mathrm{GL}_n(F)$, and a defining polynomial set $S$ cutting out a
(smooth, by Cartier's theorem in characteristic $0$) linear algebraic group
$\mathbf{G} \le \mathrm{GL}_n$ with trivial geometric unipotent radical
(`TauCeti.HasTrivialGeometricUnipotentRadical S`), such that $\mathrm{range}(j) = \mathbf{G}(F)$
and $G$ is finite or non-discrete (excluding infinite discrete lattices such as
$\mathrm{SL}_3(\mathbb{Z})$). -/
def IsReductiveLocalFieldGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : CharZero F) (_ : CompleteSpace F)
    (_ : LocallyCompactSpace F) (n : ℕ) (j : G →* Matrix.GeneralLinearGroup (Fin n) F)
    (S : Set (MvPolynomial (Fin n × Fin n × Bool) F)),
    Topology.IsClosedEmbedding j ∧ Set.range j = glZeroLocus (K := F) S ∧
      HasTrivialGeometricUnipotentRadical S ∧ (Finite G ∨ ¬ DiscreteTopology G)

@[grind =]
theorem isReductiveLocalFieldGroup_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsReductiveLocalFieldGroup G ↔
      ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : CharZero F) (_ : CompleteSpace F)
        (_ : LocallyCompactSpace F) (n : ℕ) (j : G →* Matrix.GeneralLinearGroup (Fin n) F)
        (S : Set (MvPolynomial (Fin n × Fin n × Bool) F)),
        Topology.IsClosedEmbedding j ∧ Set.range j = glZeroLocus (K := F) S ∧
          HasTrivialGeometricUnipotentRadical S ∧ (Finite G ∨ ¬ DiscreteTopology G) := Iff.rfl

private lemma not_discreteTopology_gl_of_pos (F : Type) [NontriviallyNormedField F] {n : ℕ}
    (hn : 0 < n) : ¬ DiscreteTopology (Matrix.GeneralLinearGroup (Fin n) F) := by
  intro hdisc
  obtain ⟨c, hc0, hclt⟩ := NormedField.exists_norm_lt_one F
  have hpow0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hclt
  let seq : ℕ → Matrix.GeneralLinearGroup (Fin n) F := fun k ↦
    let a : F := 1 + c ^ (k + 1)
    have ha : a ≠ 0 := fun h0 ↦ by
      have h1 : ‖c ^ (k + 1)‖ = 1 := by
        rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
      have h2 : ‖c ^ (k + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg c) hclt (Nat.succ_ne_zero k)
      linarith
    ⟨Matrix.diagonal fun _ ↦ a, Matrix.diagonal fun _ ↦ a⁻¹,
      by rw [Matrix.diagonal_mul_diagonal]; simp [mul_inv_cancel₀ ha],
      by rw [Matrix.diagonal_mul_diagonal]; simp [inv_mul_cancel₀ ha]⟩
  have h1c : Filter.Tendsto (fun k ↦ (1 : F) + c ^ (k + 1)) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using
      tendsto_const_nhds.add (hpow0.comp (Filter.tendsto_add_atTop_nat 1))
  have hdiag (g : ℕ → F) (hg : Filter.Tendsto g Filter.atTop (nhds 1)) :
      Filter.Tendsto (fun k ↦ Matrix.diagonal fun _ : Fin n ↦ g k) Filter.atTop (nhds 1) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      by_cases hij : i = j
      · subst hij; simpa using hg
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hseq : Filter.Tendsto seq Filter.atTop (nhds 1) := by
    rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
    exact (hdiag _ h1c).prodMk_nhds
      (MulOpposite.continuous_op.continuousAt.tendsto.comp
        (hdiag _ (by simpa using h1c.inv₀ one_ne_zero)))
  obtain ⟨k, hk⟩ := (hseq.eventually (by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl)).exists
  have h00 := congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) F ↦ u.1 ⟨0, hn⟩ ⟨0, hn⟩) hk
  simp only [seq, Units.val_one, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h00
  exact pow_ne_zero (k + 1) (norm_pos_iff.mp hc0)
    (add_left_cancel ((add_zero (1 : F)).trans h00)).symm

/-- Over any field `K` (arbitrary characteristic), `GL_n(K)` has no nontrivial normal unipotent
subgroup. -/
private lemma eq_one_of_normal_unipotent_gl {K : Type} [Field K] {n : ℕ}
    (U : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hnorm : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (hunip : ∀ u ∈ U, ((u : Matrix (Fin n) (Fin n) K) - 1) ^ n = 0)
    {u : Matrix.GeneralLinearGroup (Fin n) K} (hu : u ∈ U) : u = 1 := by
  classical
  by_contra hne
  set N : Matrix (Fin n) (Fin n) K := u.1 - 1
  have hN0 : N ≠ 0 := fun h ↦ hne (Units.ext (sub_eq_zero.mp h))
  have hNn : N ^ n = 0 := hunip u hu
  have hex : ∃ m : ℕ, N ^ (m + 1) = 0 := by
    cases n with
    | zero => exact (hN0 (Subsingleton.elim _ _)).elim
    | succ k => exact ⟨k, hNn⟩
  set m := Nat.find hex
  have hm1 : N ^ (m + 1) = 0 := Nat.find_spec hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hN0 (by simpa [h0] using hm1)
  have hNm : N ^ m ≠ 0 := by
    have hlt : ¬ N ^ (m - 1 + 1) = 0 := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one)
    rwa [Nat.sub_add_cancel hm_pos] at hlt
  have hex_x : ∃ x : Fin n → K, (N ^ m).mulVec x ≠ 0 := by
    by_contra hall; push Not at hall
    apply hNm; ext i j
    have := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  obtain ⟨x, hx⟩ := hex_x
  set w : Fin n → K := (N ^ m).mulVec x
  set v : Fin n → K := (N ^ (m - 1)).mulVec x
  have hNw : N.mulVec w = 0 := by
    rw [Matrix.mulVec_mulVec, ← pow_succ', hm1, Matrix.zero_mulVec]
  have hNv : N.mulVec v = w := by
    rw [Matrix.mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel hm_pos]
  have huw : u.1.mulVec w = w := by
    have := congrArg (· + w) hNw; simpa [N, Matrix.sub_mulVec] using this
  have huv : u.1.mulVec v = v + w := by
    have := congrArg (· + v) hNv; simpa [N, Matrix.sub_mulVec, add_comm] using this
  have hind : ∀ a b : K, a • w + b • v = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have hb : b • w = 0 := by
      have := congrArg N.mulVec hab
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hNw, hNv, smul_zero, zero_add,
        Matrix.mulVec_zero] at this
      exact this
    have hb0 : b = 0 := (smul_eq_zero.mp hb).resolve_right hx
    subst hb0; simp only [zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.mp hab).resolve_right hx, rfl⟩
  let F : (Fin 2 → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun c ↦ c 0 • w + c 1 • v
      map_add' := fun c d ↦ by simp [add_smul]; abel
      map_smul' := fun r c ↦ by simp [smul_add, mul_smul] }
  have hker : LinearMap.ker F = ⊥ := eq_bot_iff.mpr fun c hc ↦ by
    obtain ⟨h0, h1⟩ := hind (c 0) (c 1) hc
    ext i; fin_cases i <;> assumption
  obtain ⟨L, hLF⟩ := F.exists_leftInverse_of_injective hker
  have hLw : L w 0 = 1 ∧ L w 1 = 0 := by
    have h := congrArg (fun f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ↦ f (Pi.single 0 1)) hLF
    have hFw : F (Pi.single 0 1) = w := by simp [F]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hFw] at h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  have hLv : L v 0 = 0 ∧ L v 1 = 1 := by
    have h := congrArg (fun f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ↦ f (Pi.single 1 1)) hLF
    have hFv : F (Pi.single 1 1) = v := by simp [F]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hFv] at h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  let Glin : (Fin n → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun y ↦ y + (L y 0 - L y 1) • (v - w)
      map_add' := fun y z ↦ by
        ext i; simp only [map_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      map_smul' := fun r y ↦ by
        ext i; simp only [map_smul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  have hGw : Glin w = v := by
    ext i; simp [Glin, hLw]
  have hGv : Glin v = w := by
    ext i; simp [Glin, hLv]
  have hGsq_lin : Glin.comp Glin = LinearMap.id := LinearMap.ext fun y ↦ by
    ext i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Glin, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hLw, hLv]
    ring
  let Gmat : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' Glin
  have hGsq : Gmat * Gmat = 1 := by
    rw [← LinearMap.toMatrix'_comp, hGsq_lin, LinearMap.toMatrix'_id]
  let g : Matrix.GeneralLinearGroup (Fin n) K := ⟨Gmat, Gmat, hGsq, hGsq⟩
  have hgmw : g.1.mulVec w = v := by simpa [g, Gmat] using hGw
  have hgmv : g.1.mulVec v = w := by simpa [g, Gmat] using hGv
  let h : Matrix.GeneralLinearGroup (Fin n) K := u * (g * u * g⁻¹)
  have hhU : h ∈ U := U.mul_mem hu (hnorm g u hu)
  have hhw : (h.1 - 1).mulVec w = w + v := by
    have : h.1.mulVec w = u.1.mulVec (g.1.mulVec (u.1.mulVec (g.1.mulVec w))) := by
      change (u.1 * (Gmat * u.1 * Gmat)).mulVec w = _
      simp only [← Matrix.mulVec_mulVec, g, Gmat]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, this, hgmw, huv, Matrix.mulVec_add, hgmv, hgmw,
      Matrix.mulVec_add, huw, huv]
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hhv : (h.1 - 1).mulVec v = w := by
    have : h.1.mulVec v = u.1.mulVec (g.1.mulVec (u.1.mulVec (g.1.mulVec v))) := by
      change (u.1 * (Gmat * u.1 * Gmat)).mulVec v = _
      simp only [← Matrix.mulVec_mulVec, g, Gmat]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, this, hgmv, huw, hgmw, huv]
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hpow : ∀ k : ℕ, ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ ((h.1 - 1) ^ k).mulVec w = a • w + b • v := by
    intro k; induction k with
    | zero => exact ⟨1, 0, Or.inl one_ne_zero, by simp⟩
    | succ k ih =>
      obtain ⟨a, b, hab, hk⟩ := ih
      refine ⟨a + b, a, ?_, ?_⟩
      · by_contra h0; push Not at h0
        exact hab.elim (fun ha ↦ ha h0.2) (fun hb ↦ hb (by linear_combination h0.1 - h0.2))
      · rw [pow_succ', ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hhw, hhv, smul_add, add_smul]
        abel
  obtain ⟨a, b, hab, hwn⟩ := hpow n
  rw [hunip h hhU, Matrix.zero_mulVec] at hwn
  obtain ⟨ha, hb⟩ := hind a b hwn.symm
  exact hab.elim (fun h ↦ h ha) (fun h ↦ h hb)

/-- Every general linear group $\mathrm{GL}_n(F)$ over a characteristic-$0$ local field $F$
is a reductive local-field linear group. -/
theorem isReductiveLocalFieldGroup_gl (F : Type) [NontriviallyNormedField F] [CharZero F]
    [CompleteSpace F] [LocallyCompactSpace F] (n : ℕ) :
    IsReductiveLocalFieldGroup (Matrix.GeneralLinearGroup (Fin n) F) :=
  ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, n, MonoidHom.id _, ∅,
    Topology.IsClosedEmbedding.id, by ext A; simp [glZeroLocus],
    fun K _ _ _ ↦ ⟨⟨fun _ h ↦ h.elim, fun _ _ _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩, by
      rintro ⟨U, -, hnorm, hunip, φ, hφU, -, hφ1⟩
      exact hφ1 (eq_one_of_normal_unipotent_gl U (fun g u hu ↦ hnorm g (fun _ h ↦ h.elim) u hu)
        hunip (hφU 1))⟩,
    by rcases Nat.eq_zero_or_pos n with rfl | hn
       · left; exact inferInstance
       · right; exact not_discreteTopology_gl_of_pos F hn⟩

/-- Sharpness witness: the 2×2 upper-triangular unipotent group fails
`TauCeti.HasTrivialGeometricUnipotentRadical` over every field `F` (including `ℂ`, `ℚ_p`, and
`𝔽_q((t))`), confirming that non-reductive unipotent groups are excluded. -/
theorem not_hasTrivialGeometricUnipotentRadical_unipotent2 (F : Type) [Field F] :
    ¬ HasTrivialGeometricUnipotentRadical (F := F) (n := 2)
      { MvPolynomial.X (0, 0, false) - 1, MvPolynomial.X (1, 1, false) - 1,
        MvPolynomial.X (1, 0, false) } := by
  intro hred
  let S : Set (MvPolynomial (Fin 2 × Fin 2 × Bool) F) :=
    { MvPolynomial.X (0, 0, false) - 1, MvPolynomial.X (1, 1, false) - 1,
      MvPolynomial.X (1, 0, false) }
  suffices h : ∀ (K : Type) [Field K] [Algebra F K] [IsAlgClosed K],
      HasTrivialGeometricUnipotentRadical (F := F) (n := 2) S → False from
    h (AlgebraicClosure F) hred
  intro K _ _ _ hK
  obtain ⟨hgrp, hno⟩ := hK K
  let U : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K) :=
    { carrier := glZeroLocus S
      one_mem' := hgrp.1
      mul_mem' := fun ha hb ↦ hgrp.2.1 _ ha _ hb
      inv_mem' := fun ha ↦ hgrp.2.2 _ ha }
  have hmem : ∀ A : Matrix.GeneralLinearGroup (Fin 2) K,
      A ∈ U ↔ A.1 0 0 = 1 ∧ A.1 1 1 = 1 ∧ A.1 1 0 = 0 := fun A ↦ by
    simp only [U, Subgroup.mem_mk, glZeroLocus, S, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, map_sub, map_one,
      MvPolynomial.map_X, MvPolynomial.eval_X, sub_eq_zero]
    simp
  have hsq0 (a b : K) :
      Matrix.single (0 : Fin 2) (1 : Fin 2) a * Matrix.single (0 : Fin 2) (1 : Fin 2) b = 0 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
  have hmul_single (a b : K) :
      ((1 : Matrix (Fin 2) (Fin 2) K) + Matrix.single (0 : Fin 2) (1 : Fin 2) a) *
        (1 + Matrix.single (0 : Fin 2) (1 : Fin 2) b) =
        1 + Matrix.single (0 : Fin 2) (1 : Fin 2) (a + b) := by
    rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, hsq0, add_zero, add_assoc,
      ← Matrix.single_add]
  let φ : Multiplicative K →* Matrix.GeneralLinearGroup (Fin 2) K :=
    { toFun := fun t ↦
        ⟨1 + Matrix.single (0 : Fin 2) (1 : Fin 2) t.toAdd,
         1 + Matrix.single (0 : Fin 2) (1 : Fin 2) (-t.toAdd),
         by rw [hmul_single, add_neg_cancel, Matrix.single_zero, add_zero],
         by rw [hmul_single, neg_add_cancel, Matrix.single_zero, add_zero]⟩
      map_one' := Units.ext (by simp)
      map_mul' := fun a b ↦ Units.ext (by
        change (1 : Matrix (Fin 2) (Fin 2) K) +
            Matrix.single (0 : Fin 2) (1 : Fin 2) (a.toAdd + b.toAdd) =
          (1 + Matrix.single (0 : Fin 2) (1 : Fin 2) a.toAdd) *
            (1 + Matrix.single (0 : Fin 2) (1 : Fin 2) b.toAdd)
        exact (hmul_single _ _).symm) }
  have hφ (t : K) : (φ (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) K) =
      1 + Matrix.single (0 : Fin 2) (1 : Fin 2) t := rfl
  refine hno ⟨U, fun _ h ↦ h, fun g hg u hu ↦ U.mul_mem (U.mul_mem hg hu) (U.inv_mem hg),
    fun u hu ↦ ?_, φ, fun t ↦ (hmem _).mpr ⟨by simp [hφ], by simp [hφ], by simp [hφ]⟩,
    fun i j ↦ ?_, fun h1 ↦ by
      have := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) K ↦ u.1 0 1) h1
      simp [hφ] at this⟩
  · obtain ⟨h00, h11, h10⟩ := (hmem u).mp hu
    have hN : (u : Matrix (Fin 2) (Fin 2) K) - 1 =
        Matrix.single (0 : Fin 2) (1 : Fin 2) (u.1 0 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h10]
    rw [hN, sq, hsq0]
  · fin_cases i <;> fin_cases j
    · exact ⟨1, fun t ↦ by simp [hφ]⟩
    · exact ⟨Polynomial.X, fun t ↦ by simp [hφ]⟩
    · exact ⟨0, fun t ↦ by simp [hφ]⟩
    · exact ⟨1, fun t ↦ by simp [hφ]⟩

/-- Sharpness witness: the discrete infinite linear group $\mathrm{SL}_3(\mathbb{Z})$ is NOT a
reductive local-field linear group (Baum--Connes for $\mathrm{SL}_3(\mathbb{Z})$ remains an open
conjecture). -/
theorem not_isReductiveLocalFieldGroup_sl3_int :
    ¬ IsReductiveLocalFieldGroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) := by
  rintro ⟨_, _, _, _, _, _, _, _, -, -, -, hfin | hndisc⟩
  · let f : ℤ → Matrix.SpecialLinearGroup (Fin 3) ℤ := fun k ↦
      ⟨Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then k else 0, by
        simp [Matrix.det_fin_three]⟩
    have : Infinite (Matrix.SpecialLinearGroup (Fin 3) ℤ) :=
      Infinite.of_injective f fun a b hab ↦ by
        simpa [f] using congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) ℤ ↦ M.1 0 1) hab
    exact not_finite (Matrix.SpecialLinearGroup (Fin 3) ℤ)
  · exact hndisc inferInstance

/-- Any general linear group $\mathrm{GL}_n(F)$ over a locally compact topological ring $F$ is
locally compact (via the closed embedding `A ↦ (A, A⁻¹)` into `M_n(F) × M_n(F)`). -/
theorem locallyCompactSpace_generalLinearGroup (F : Type*) [CommRing F] [TopologicalSpace F]
    [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F] (n : ℕ) :
    LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin n) F) := by
  let M := Matrix (Fin n) (Fin n) F
  let φ : Matrix.GeneralLinearGroup (Fin n) F → M × M := fun u ↦ (u.val, u.inv)
  have hcl : IsClosed (Set.range φ) := by
    rw [show Set.range φ = {p : M × M | p.1 * p.2 = 1 ∧ p.2 * p.1 = 1} by
      ext ⟨A, B⟩
      exact ⟨fun ⟨u, hu⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu; exact ⟨u.val_inv, u.inv_val⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨A, B, h1, h2⟩, rfl⟩⟩]
    exact (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)
  let eOp : Mᵐᵒᵖ ≃ₜ M :=
    { toEquiv := MulOpposite.opEquiv.symm, continuous_toFun := MulOpposite.continuous_unop
      continuous_invFun := MulOpposite.continuous_op }
  have hemb : Topology.IsClosedEmbedding φ :=
    ⟨((Homeomorph.refl M).prodCongr eOp).isEmbedding.comp
      ⟨Units.isInducing_embedProduct, Units.embedProduct_injective M⟩, hcl⟩
  have _ : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  exact hemb.locallyCompactSpace

/-- Non-tautology witness: the non-locally-compact Hilbert group
`Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)` is not a reductive local-field linear group. -/
theorem not_isReductiveLocalFieldGroup_multiplicative_ell2_real :
    ¬ IsReductiveLocalFieldGroup (Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rintro ⟨F, _, _, _, _, n, j, _, hj, -⟩
  have _ : LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin n) F) :=
    locallyCompactSpace_generalLinearGroup F n
  have _ : LocallyCompactSpace (lp (fun _ : ℕ ↦ ℝ) 2) := hj.locallyCompactSpace
  obtain ⟨K, hKcomp, hKnhd⟩ := exists_compact_mem_nhds (0 : lp (fun _ : ℕ ↦ ℝ) 2)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hKnhd
  exact not_finiteDimensional_ell2_real
    (FiniteDimensional.of_isCompact_closedBall ℝ (half_pos hr)
      (hKcomp.of_isClosed_subset Metric.isClosed_closedBall
        ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)))

/-- Green's universal property characterizing $G$ as the **graph product** of vertex groups
`H : V → Type u` over a symmetric irreflexive adjacency relation `r : V → V → Prop`. -/
def IsGraphProductGroup (V : Type*) (r : V → V → Prop) (H : V → Type u) [∀ v, Group (H v)]
    (G : Type u) [Group G] : Prop :=
  (∀ u v, r u v → r v u) ∧ (∀ v, ¬ r v v) ∧
    ∃ ι : ∀ v, H v →* G,
      (∀ u v, r u v → ∀ (x : H u) (y : H v), Commute (ι u x) (ι v y)) ∧
      ∀ (Q : Type u) [Group Q] (f : ∀ v, H v →* Q),
        (∀ u v, r u v → ∀ (x : H u) (y : H v), Commute (f u x) (f v y)) →
        ∃! φ : G →* Q, ∀ v, φ.comp (ι v) = f v

@[grind =]
theorem isGraphProductGroup_iff (V : Type*) (r : V → V → Prop) (H : V → Type u) [∀ v, Group (H v)]
    (G : Type u) [Group G] :
    IsGraphProductGroup V r H G ↔
      (∀ u v, r u v → r v u) ∧ (∀ v, ¬ r v v) ∧
        ∃ ι : ∀ v, H v →* G,
          (∀ u v, r u v → ∀ (x : H u) (y : H v), Commute (ι u x) (ι v y)) ∧
          ∀ (Q : Type u) [Group Q] (f : ∀ v, H v →* Q),
            (∀ u v, r u v → ∀ (x : H u) (y : H v), Commute (f u x) (f v y)) →
            ∃! φ : G →* Q, ∀ v, φ.comp (ι v) = f v := Iff.rfl

/-- Two-vertex group family on `ULift Bool` sending `⟨false⟩ ↦ G₁` and `⟨true⟩ ↦ G₂`. -/
abbrev uliftBoolGroupFam (G₁ G₂ : Type u) : ULift.{u} Bool → Type u
  | ⟨false⟩ => G₁
  | ⟨true⟩ => G₂

/-- Vertexwise `Group` structure on `TauCeti.uliftBoolGroupFam`. -/
@[instance_reducible]
def instGroupUliftBoolGroupFam (G₁ G₂ : Type u) [Group G₁] [Group G₂] :
    ∀ b : ULift.{u} Bool, Group (uliftBoolGroupFam G₁ G₂ b)
  | ⟨false⟩ => ‹Group G₁›
  | ⟨true⟩ => ‹Group G₂›

attribute [local instance] instGroupUliftBoolGroupFam

/-- Binary direct products $G_1 \times G_2$ are graph products over the complete two-vertex graph
on `ULift Bool`. -/
theorem isGraphProductGroup_prod (G₁ G₂ : Type u) [Group G₁] [Group G₂] :
    IsGraphProductGroup (ULift.{u} Bool) (· ≠ ·) (uliftBoolGroupFam G₁ G₂) (G₁ × G₂) := by
  let ι : ∀ b : ULift.{u} Bool, uliftBoolGroupFam G₁ G₂ b →* G₁ × G₂
    | ⟨false⟩ => MonoidHom.inl G₁ G₂
    | ⟨true⟩ => MonoidHom.inr G₁ G₂
  refine ⟨fun _ _ h ↦ h.symm, fun _ h ↦ h rfl, ι, fun ⟨u⟩ ⟨v⟩ huv x y ↦ ?_, fun Q _ f hf ↦ ?_⟩
  · cases u <;> cases v
    · exact (huv rfl).elim
    · exact Prod.ext (by simp [ι]) (by simp [ι])
    · exact Prod.ext (by simp [ι]) (by simp [ι])
    · exact (huv rfl).elim
  · refine ⟨{ toFun := fun p ↦ f ⟨false⟩ p.1 * f ⟨true⟩ p.2, map_one' := by simp
              map_mul' := fun p q ↦ by
                have hc := hf ⟨true⟩ ⟨false⟩ (by decide) p.2 q.1
                simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]
                congr 1; rw [← mul_assoc, hc.symm.eq, mul_assoc] },
            fun ⟨v⟩ ↦ by cases v <;> (ext x; simp [ι]), fun ψ hψ ↦ by
              ext ⟨x, y⟩
              calc ψ (x, y) = ψ ((x, 1) * (1, y)) := congrArg ψ (by simp)
                _ = ψ (x, 1) * ψ (1, y) := map_mul ψ _ _
                _ = f ⟨false⟩ x * f ⟨true⟩ y :=
                  congrArg₂ (· * ·) (DFunLike.congr_fun (hψ ⟨false⟩) x)
                    (DFunLike.congr_fun (hψ ⟨true⟩) y)⟩

/-- Every free group `FreeGroup ι` is the graph product of copies of `ULift (Multiplicative ℤ)`
over the empty graph on `ι`. -/
theorem isGraphProductGroup_freeGroup (ι : Type u) :
    IsGraphProductGroup ι (fun _ _ ↦ False) (fun _ ↦ ULift.{u} (Multiplicative ℤ))
      (FreeGroup ι) := by
  let emb : ∀ v : ι, ULift.{u} (Multiplicative ℤ) →* FreeGroup ι := fun v ↦
    { toFun := fun n ↦ FreeGroup.of v ^ Multiplicative.toAdd n.down, map_one' := zpow_zero _
      map_mul' := fun a b ↦ zpow_add _ (Multiplicative.toAdd a.down) (Multiplicative.toAdd b.down) }
  refine ⟨fun _ _ h ↦ h, fun _ h ↦ h, emb, fun _ _ h ↦ h.elim, fun Q _ f _ ↦
    ⟨FreeGroup.lift (fun v ↦ f v ⟨Multiplicative.ofAdd 1⟩), fun v ↦ ?_, fun ψ hψ ↦ ?_⟩⟩
  · ext ⟨n⟩
    change FreeGroup.lift (fun v ↦ f v ⟨Multiplicative.ofAdd 1⟩)
        (FreeGroup.of v ^ Multiplicative.toAdd n) = f v ⟨n⟩
    rw [map_zpow, FreeGroup.lift_apply_of, ← map_zpow]
    congr 1; apply ULift.ext; apply Multiplicative.toAdd.injective; simp
  · refine FreeGroup.ext_hom _ _ fun v ↦ ?_
    simpa [emb] using DFunLike.congr_fun (hψ v) ⟨Multiplicative.ofAdd 1⟩

/-- Non-tautology witness: $\mathbb{Z}$ is not the graph product of two copies of
$(\mathbb{Z}/4\mathbb{Z})^\times$. -/
theorem not_isGraphProductGroup_units_zmod_four_multiplicative_int :
    ¬ IsGraphProductGroup (Fin 2) (· ≠ ·) (fun _ ↦ (ZMod 4)ˣ) (Multiplicative ℤ) := by
  rintro ⟨_, _, ι, _, hU⟩
  obtain ⟨_, _, huniq⟩ := hU (Multiplicative ℤ) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ Commute.one_left _)
  have hsq : ∀ u : (ZMod 4)ˣ, u ^ (2 : ℕ) = 1 := by decide
  have htriv : ∀ v : Fin 2, (MonoidHom.id (Multiplicative ℤ)).comp (ι v) = 1 := fun v ↦
    DFunLike.ext _ _ fun u ↦ (IsMulTorsionFree.zpow_eq_one_iff_left (by decide : (2 : ℤ) ≠ 0)).mp
      (by change (ι v u) ^ (2 : ℕ) = 1; rw [← map_pow, hsq u, map_one])
  have hid : MonoidHom.id (Multiplicative ℤ) = 1 :=
    (huniq (MonoidHom.id _) htriv).trans (huniq 1 fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl).symm
  exact one_ne_zero (Multiplicative.ofAdd.injective
    (DFunLike.congr_fun hid (Multiplicative.ofAdd 1)))

/-- The inductive Bartels--Lück--Reich **Farrell--Jones class** $\mathcal{FJ}$ of discrete groups,
generated by word-hyperbolic groups, $\mathrm{CAT}(0)$ groups, virtually solvable groups, lattices
in almost-connected real Lie groups, and $\mathrm{GL}_n(\mathbb{Z})$, and closed under injective
homomorphisms, finite-index overgroups, directed unions, graph products, and virtually cyclic
extensions. -/
inductive InFarrellJonesClass : ∀ (G : Type u) [Group G], Prop
  | of_wordHyperbolic {G : Type u} [Group G] :
      IsWordHyperbolicGroup G → InFarrellJonesClass G
  | of_catZero {G : Type u} [Group G] :
      IsCATZeroGroup G → InFarrellJonesClass G
  | of_virtuallySolvable {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex] :
      Group.IsSolvable H → InFarrellJonesClass G
  | of_lattice (L : Type) [Group L] [TopologicalSpace L] [MeasurableSpace L] [BorelSpace L]
      (μ : Measure L) [Measure.IsHaarMeasure μ] {G : Type u} [Group G] (j : G →* L) (F : Set L) :
      IsAlmostConnectedRealLieGroup L → Function.Injective j → IsClosed (Set.range j) →
      DiscreteTopology (Set.range j) → MeasurableSet F →
      (⋃ γ : G, (fun x : L ↦ j γ * x) '' F) = Set.univ → μ F < ⊤ → InFarrellJonesClass G
  | of_gl_int (n : ℕ) {G : Type u} [Group G] :
      (G ≃* Matrix.GeneralLinearGroup (Fin n) ℤ) → InFarrellJonesClass G
  | of_injective_hom {G H : Type u} [Group G] [Group H] (f : H →* G) :
      Function.Injective f → InFarrellJonesClass G → InFarrellJonesClass H
  | of_finiteIndex {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex] :
      InFarrellJonesClass H → InFarrellJonesClass G
  | of_directed_iSup {G I : Type u} [Group G] [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (H : I → Subgroup G) :
      Monotone H → (⨆ i, H i) = ⊤ → (∀ i, InFarrellJonesClass (H i)) → InFarrellJonesClass G
  | of_graphProduct {V G : Type u} [Group G] (r : V → V → Prop) (H : V → Type u)
      [∀ v, Group (H v)] :
      IsGraphProductGroup V r H G → (∀ v, InFarrellJonesClass (H v)) → InFarrellJonesClass G
  | of_vcyc_extension {G Q : Type u} [Group G] [Group Q] (π : G →* Q) :
      InFarrellJonesClass Q →
      (∀ V ∈ virtuallyCyclicSubgroupFamily Q, InFarrellJonesClass (V.comap π)) →
      InFarrellJonesClass G

/-- Every subgroup of a group in `TauCeti.InFarrellJonesClass` belongs to
`TauCeti.InFarrellJonesClass`. -/
theorem InFarrellJonesClass.subgroup {G : Type u} [Group G] (hG : InFarrellJonesClass G)
    (H : Subgroup G) : InFarrellJonesClass H :=
  InFarrellJonesClass.of_injective_hom H.subtype H.subtype_injective hG

/-- Every finite group belongs to `TauCeti.InFarrellJonesClass`. -/
theorem inFarrellJonesClass_of_finite (G : Type u) [Group G] [Finite G] :
    InFarrellJonesClass G :=
  InFarrellJonesClass.of_wordHyperbolic (isWordHyperbolicGroup_of_finite G)

/-- `Multiplicative ℤ` belongs to `TauCeti.InFarrellJonesClass`. -/
theorem inFarrellJonesClass_multiplicative_int : InFarrellJonesClass (Multiplicative ℤ) :=
  InFarrellJonesClass.of_virtuallySolvable (⊤ : Subgroup (Multiplicative ℤ)) inferInstance

/-- Binary direct products preserve `TauCeti.InFarrellJonesClass`. -/
theorem inFarrellJonesClass_prod {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    (h₁ : InFarrellJonesClass G₁) (h₂ : InFarrellJonesClass G₂) :
    InFarrellJonesClass (G₁ × G₂) :=
  InFarrellJonesClass.of_graphProduct (· ≠ ·) (uliftBoolGroupFam G₁ G₂)
    (isGraphProductGroup_prod G₁ G₂) fun
      | ⟨false⟩ => h₁
      | ⟨true⟩ => h₂

/-- Every free group `FreeGroup ι` belongs to `TauCeti.InFarrellJonesClass`. -/
theorem inFarrellJonesClass_freeGroup (ι : Type u) : InFarrellJonesClass (FreeGroup ι) :=
  InFarrellJonesClass.of_graphProduct (fun _ _ ↦ False) (fun _ ↦ ULift.{u} (Multiplicative ℤ))
    (isGraphProductGroup_freeGroup ι) fun _ ↦
      InFarrellJonesClass.of_virtuallySolvable (⊤ : Subgroup (ULift.{u} (Multiplicative ℤ)))
        inferInstance

end GroupClasses

end TauCeti
