module

public import PaperLib.GroupTheory.GraphOfGroups.BassSerreTree
public import PaperLib.GroupTheory.GraphOfGroups.Morphism
public import PaperLib.GroupTheory.GraphOfGroups.QuotientTree
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Torsion

import PaperLib.GroupTheory.Geometric.CylinderTree.Acylindricity
import PaperLib.GroupTheory.Geometric.CylinderTree.Basic
import PaperLib.GroupTheory.Geometric.CylinderTree.Tree
import PaperLib.GroupTheory.GraphOfGroups.FundamentalGroupoid
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.CoprodI
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.DoubleCoset.Orbits

/-!
# Subgroup Decompositions on Trees and Kurosh's Subgroup Theorem

Restricting an inversion-free action of a group `G` on a Serre tree `T` to any subgroup `H ≤ G`
produces an `H`-tree `T.restrictSubgroup H` and a natural quotient covering morphism
`T.quotientSubgroupHom H : T.toSerreGraph.quotientGraph H → T.toSerreGraph.quotientGraph G`.
This module establishes the conjugate-intersection stabilizer formulas and double-coset fiber
bijections for `T.quotientSubgroupHom H`, the free-intersection subgroup theorem together with its
torsion-stabilizer and homomorphism-kernel specializations, the free-product splitting of `π₁Tree`
when all edge groups are subsingletons, and Kurosh's subgroup theorem both on `G`-trees with
trivial dart stabilizers and for arbitrary indexed free products `Monoid.CoprodI`.

## Main declarations

* `TauCeti.GTree.instIsGraphAction`, `TauCeti.GTree.instHasNoInversions`,
  `TauCeti.GTree.restrictSubgroup`, `TauCeti.GTree.congrGroup`,
  `TauCeti.GTree.quotientSubgroupHom`:
  graph-action instances on `GTree`, subgroup restriction `Res_H^G(T)`, isomorphism transport, and
  the natural quotient covering morphism `H \ T → G \ T`.
* `TauCeti.GTree.map_stabilizer_subgroup_smul_vertex`, `TauCeti.GTree.stabilizer_restrict_dart`,
  `TauCeti.GTree.vertexFiberEquivDoubleCoset`, `TauCeti.GTree.geomEdgeFiberEquivDoubleCoset`:
  conjugate-intersection stabilizer formulas and explicit double-coset bijections onto vertex and
  geometric-edge fibers of `quotientSubgroupHom`.
* `TauCeti.GTree.isFreeGroup_subgroup_of_inf_stabilizer_eq_bot`,
  `TauCeti.GTree.isFreeGroup_subgroup_of_torsion_stabilizer`,
  `TauCeti.GTree.isFreeGroup_subgroup_of_finite_stabilizer`,
  `TauCeti.GraphOfGroups.π₁Tree.isFreeGroup_ker_of_injective_of`:
  the free-intersection subgroup theorem and its torsion-stabilizer and homomorphism-kernel
  specializations.
* `TauCeti.GraphOfGroups.π₁Tree.equivCoprodIFreeGroup`, `TauCeti.GTree.kuroshSubgroupEquiv`,
  `Monoid.CoprodI.starSerreGraph`, `Monoid.CoprodI.starGraphOfGroups`,
  `Monoid.CoprodI.starπ₁TreeEquivCoprodI`, `Monoid.CoprodI.bassSerreGTree`,
  `Monoid.CoprodI.kuroshSubgroupEquiv`, `Monoid.CoprodI.exists_kurosh_decomposition`,
  `Monoid.CoprodI.exists_nontrivial_free_ker_folding`:
  splitting of `π₁Tree` over subsingleton edge groups, Kurosh's subgroup theorem on edge-free
  `G`-trees, Kurosh's subgroup theorem for `Monoid.CoprodI` via the bipartite star `G`-tree, and a
  nontrivial free-kernel witness on `Multiplicative ℤ ∗ Multiplicative ℤ`.
-/

public section

open scoped Pointwise
universe u v w x

namespace TauCeti

namespace SerreGraph

/-- Restricting a Serre-graph action of `G` on `Γ` to `H ≤ G` is a graph action. -/
instance instIsGraphActionSubgroup {Γ : SerreGraph.{u, v}} {G : Type w} [Group G]
    [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G] (H : Subgroup G) : Γ.IsGraphAction H :=
  ⟨fun h e ↦ IsGraphAction.src_smul (h : G) e, fun h e ↦ IsGraphAction.rev_smul (h : G) e⟩

/-- Restricting an inversion-free dart action of `G` on `Γ` to `H ≤ G` remains inversion-free. -/
instance instHasNoInversionsSubgroup {Γ : SerreGraph.{u, v}} {G : Type w} [Group G]
    [MulAction G Γ.E] [Γ.HasNoInversions G] (H : Subgroup G) : Γ.HasNoInversions H :=
  ⟨fun h e ↦ HasNoInversions.no_inversion (h : G) e⟩

/-- Any Serre tree `Γ` carries the canonical full-dart spanning tree `Set.univ`. -/
@[expose] def spanningTreeOfIsTree {Γ : SerreGraph.{u, v}} (hΓ : Γ.IsTree) : Γ.SpanningTree :=
  ⟨Set.univ, fun _ _ ↦ Set.mem_univ _,
    let j : Γ.Hom (Γ.restrict Set.univ fun _ _ ↦ Set.mem_univ _) :=
      ⟨id, fun e ↦ ⟨e, Set.mem_univ e⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (isTree_iff _).mpr ⟨j.connected_of_surjective Function.surjective_id hΓ.connected,
      (Γ.isAcyclic_restrict_iff _ _).mpr fun _ p hp _ ↦ hΓ.eq_nil_of_isReduced Γ p hp⟩⟩

/-- The dart set of `TauCeti.SerreGraph.spanningTreeOfIsTree hΓ` is `Set.univ`. -/
@[simp, grind =] theorem spanningTreeOfIsTree_darts {Γ : SerreGraph.{u, v}} (hΓ : Γ.IsTree) :
    (spanningTreeOfIsTree hΓ).darts = Set.univ := (rfl)

end SerreGraph

namespace GTree
open SerreGraph _root_.MulAction

/-! ### Subgroup restriction and natural quotient covering morphism -/

section RestrictAndCovering
variable {G : Type w} [Group G] (T : GTree.{u, v} G)

/-- Every `G`-tree acts on its underlying Serre graph by graph automorphisms. -/
instance instIsGraphAction : T.toSerreGraph.IsGraphAction G := ⟨T.src_smul, T.rev_smul⟩

/-- Every `G`-tree acts on its darts without edge inversions. -/
instance instHasNoInversions : T.toSerreGraph.HasNoInversions G := ⟨T.smul_ne_rev⟩

/-- Restrict a `G`-tree `T` to a subgroup `H ≤ G` along `H.subtype : H →* G`. -/
@[expose] def restrictSubgroup (H : Subgroup G) : GTree.{u, v} H :=
  ⟨T.toSerreGraph, T.isTree, T.action.comp H.subtype, fun h e ↦ T.action_smul_ne_rev h.1 e⟩

/-- Definitional unfolding of `TauCeti.GTree.restrictSubgroup`. -/
theorem restrictSubgroup_def (H : Subgroup G) : T.restrictSubgroup H =
    ⟨T.toSerreGraph, T.isTree, T.action.comp H.subtype, fun h e ↦ T.action_smul_ne_rev h.1 e⟩ :=
  (rfl)

/-- The underlying Serre graph of `T.restrictSubgroup H` is `T.toSerreGraph`. -/
@[simp, grind =] theorem restrictSubgroup_toSerreGraph (H : Subgroup G) :
    (T.restrictSubgroup H).toSerreGraph = T.toSerreGraph := (rfl)

/-- The action homomorphism of `T.restrictSubgroup H` is `T.action.comp H.subtype`. -/
@[simp, grind =] theorem restrictSubgroup_action (H : Subgroup G) :
    (T.restrictSubgroup H).action = T.action.comp H.subtype := (rfl)

/-- The `H`-action on vertices of `T.restrictSubgroup H` agrees with the ambient `G`-action. -/
@[simp, grind =] theorem restrictSubgroup_smul_vertex (H : Subgroup G) (h : H) (x : T.V) :
    (h • (x : (T.restrictSubgroup H).V)) = (h : G) • x := (rfl)

/-- The `H`-action on darts of `T.restrictSubgroup H` agrees with the ambient `G`-action. -/
@[simp, grind =] theorem restrictSubgroup_smul_dart (H : Subgroup G) (h : H) (e : T.E) :
    (h • (e : (T.restrictSubgroup H).E)) = (h : G) • e := (rfl)

/-- Transport a `G`-tree action across a group isomorphism `φ : G ≃* G'`. -/
@[expose] def congrGroup {G' : Type*} [Group G'] (φ : G ≃* G') : GTree.{u, v} G' :=
  ⟨T.toSerreGraph, T.isTree, T.action.comp φ.symm.toMonoidHom,
    fun g' e ↦ T.action_smul_ne_rev (φ.symm g') e⟩

/-- The underlying Serre graph of `T.congrGroup φ` is `T.toSerreGraph`. -/
@[simp, grind =] theorem congrGroup_toSerreGraph {G' : Type*} [Group G'] (φ : G ≃* G') :
    (T.congrGroup φ).toSerreGraph = T.toSerreGraph := (rfl)

/-- Transporting a `G`-tree along `φ : G ≃* G'` maps vertex stabilizers by `φ`. -/
protected theorem stabilizer_congrGroup_vertex {G' : Type*} [Group G'] (φ : G ≃* G') (x : T.V) :
    @stabilizer G' (T.congrGroup φ).V _ (T.congrGroup φ).instMulActionV x =
      (stabilizer G x).map φ.toMonoidHom := by
  ext g'; change (φ.symm g' • x = x) ↔ _; rw [Subgroup.mem_map]
  exact ⟨fun h ↦ ⟨φ.symm g', h, φ.apply_symm_apply g'⟩,
    fun ⟨g, hg, heq⟩ ↦ heq ▸ (congrArg (· • x) (φ.symm_apply_apply g)).trans hg⟩

/-- Transporting a `G`-tree along `φ : G ≃* G'` maps dart stabilizers by `φ`. -/
protected theorem stabilizer_congrGroup_dart {G' : Type*} [Group G'] (φ : G ≃* G') (e : T.E) :
    @stabilizer G' (T.congrGroup φ).E _ (T.congrGroup φ).instMulActionE e =
      (stabilizer G e).map φ.toMonoidHom := by
  ext g'; change (φ.symm g' • e = e) ↔ _; rw [Subgroup.mem_map]
  exact ⟨fun h ↦ ⟨φ.symm g', h, φ.apply_symm_apply g'⟩,
    fun ⟨g, hg, heq⟩ ↦ heq ▸ (congrArg (· • e) (φ.symm_apply_apply g)).trans hg⟩

/-- Natural quotient covering morphism `H \ T → G \ T` sending each `H`-orbit to its `G`-orbit. -/
def quotientSubgroupHom (H : Subgroup G) :
    (T.toSerreGraph.quotientGraph H).Hom (T.toSerreGraph.quotientGraph G) :=
  ⟨Quotient.map' id fun _ _ ⟨h, hh⟩ ↦ ⟨(h : G), hh⟩,
   Quotient.map' id fun _ _ ⟨h, hh⟩ ↦ ⟨(h : G), hh⟩,
   fun v ↦ Quotient.inductionOn' v fun _ ↦ rfl, fun d ↦ Quotient.inductionOn' d fun _ ↦ rfl⟩

/-- Definitional unfolding of `TauCeti.GTree.quotientSubgroupHom`. -/
theorem quotientSubgroupHom_def (H : Subgroup G) : T.quotientSubgroupHom H =
    ⟨Quotient.map' id fun _ _ ⟨h, hh⟩ ↦ ⟨(h : G), hh⟩,
     Quotient.map' id fun _ _ ⟨h, hh⟩ ↦ ⟨(h : G), hh⟩,
     fun v ↦ Quotient.inductionOn' v fun _ ↦ rfl, fun d ↦ Quotient.inductionOn' d fun _ ↦ rfl⟩ :=
  (rfl)

/-- On vertex orbits, `T.quotientSubgroupHom H` sends the `H`-orbit of `x` to its `G`-orbit. -/
@[simp, grind =] theorem quotientSubgroupHom_mapV_mk (H : Subgroup G) (x : T.V) :
    (T.quotientSubgroupHom H).mapV ((T.toSerreGraph.quotientHom H).mapV x) =
      (T.toSerreGraph.quotientHom G).mapV x := by
  rw [quotientSubgroupHom_def, SerreGraph.quotientHom_mapV_def, SerreGraph.quotientHom_mapV_def]
  rfl

/-- On dart orbits, `T.quotientSubgroupHom H` sends the `H`-orbit of `e` to its `G`-orbit. -/
@[simp, grind =] theorem quotientSubgroupHom_mapE_mk (H : Subgroup G) (e : T.E) :
    (T.quotientSubgroupHom H).mapE ((T.toSerreGraph.quotientHom H).mapE e) =
      (T.toSerreGraph.quotientHom G).mapE e := by
  rw [quotientSubgroupHom_def, SerreGraph.quotientHom_mapE_def, SerreGraph.quotientHom_mapE_def]
  rfl

/-- Composing `T.quotientSubgroupHom H` with the `H`-quotient morphism yields the `G`-quotient
morphism. -/
@[simp, grind =] theorem quotientSubgroupHom_comp_quotientHom (H : Subgroup G) :
    Hom.comp (T.quotientSubgroupHom H) (T.toSerreGraph.quotientHom H) =
      T.toSerreGraph.quotientHom G := by
  apply Hom.ext
  · rw [Hom.comp_mapV]; exact funext (T.quotientSubgroupHom_mapV_mk H)
  · rw [Hom.comp_mapE]; exact funext (T.quotientSubgroupHom_mapE_mk H)

/-- Compatibility of `T.quotientSubgroupHom H` on geometric-edge orbits. -/
@[grind =] theorem quotientSubgroupHom_mapGeomEdge_mk (H : Subgroup G) (e : T.E) :
    (T.quotientSubgroupHom H).mapGeomEdge
        ((T.toSerreGraph.quotientGraph H).toGeomEdge ((T.toSerreGraph.quotientHom H).mapE e)) =
      (T.toSerreGraph.quotientGraph G).toGeomEdge ((T.toSerreGraph.quotientHom G).mapE e) := by
  rw [(T.quotientSubgroupHom H).mapGeomEdge_toGeomEdge, quotientSubgroupHom_mapE_mk]

/-- Elements fixing a dart `e` of a `G`-tree fix its source vertex `T.src e`. -/
theorem stabilizer_dart_le_src (e : T.E) :
    MulAction.stabilizer G e ≤ MulAction.stabilizer G (T.src e) :=
  fun _ hg ↦ by rw [MulAction.mem_stabilizer_iff, ← T.src_smul, hg]

/-- Elements fixing a dart `e` of a `G`-tree fix its target vertex `T.tgt e`. -/
theorem stabilizer_dart_le_tgt (e : T.E) :
    MulAction.stabilizer G e ≤ MulAction.stabilizer G (T.tgt e) :=
  fun _ hg ↦ by rw [MulAction.mem_stabilizer_iff, ← T.tgt_smul, hg]

end RestrictAndCovering

/-! ### Double-coset fiber bijections and stabilizer formulas -/

section DoubleCosetFibers
variable {G : Type w} [Group G] (T : GTree.{u, v} G) (H : Subgroup G)

/-- For any `x : T.V`, the image in `G` of the `H`-stabilizer of `x` is `H ⊓ stabilizer G x`. -/
@[simp, grind =] theorem map_stabilizer_subgroup_vertex (x : T.V) :
    (stabilizer H x).map H.subtype = H ⊓ stabilizer G x := by
  ext k; simp only [Subgroup.mem_map, Subgroup.coe_subtype, mem_stabilizer_iff, Subgroup.mem_inf,
    Subgroup.smul_def]
  exact ⟨fun ⟨h, hk, heq⟩ ↦ heq ▸ ⟨h.2, hk⟩, fun ⟨hkH, hk⟩ ↦ ⟨⟨k, hkH⟩, hk, rfl⟩⟩

/-- **Vertex Stabilizer Formula**: `(stabilizer H (g • x₀)).map H.subtype` equals
`H ⊓ MulAut.conj g • stabilizer G x₀`. -/
theorem map_stabilizer_subgroup_smul_vertex (x₀ : T.V) (g : G) :
    (stabilizer H (g • x₀)).map H.subtype = H ⊓ MulAut.conj g • stabilizer G x₀ := by
  rw [map_stabilizer_subgroup_vertex, stabilizer_smul_eq_stabilizer_map_conj,
    Subgroup.pointwise_smul_def]; congr 1

/-- For any `e : T.E`, the image in `G` of the `H`-stabilizer of `e` is `H ⊓ stabilizer G e`. -/
@[simp, grind =] theorem map_stabilizer_subgroup_dart (e : T.E) :
    (stabilizer H e).map H.subtype = H ⊓ stabilizer G e := by
  ext k; simp only [Subgroup.mem_map, Subgroup.coe_subtype, mem_stabilizer_iff, Subgroup.mem_inf,
    Subgroup.smul_def]
  exact ⟨fun ⟨h, hk, heq⟩ ↦ heq ▸ ⟨h.2, hk⟩, fun ⟨hkH, hk⟩ ↦ ⟨⟨k, hkH⟩, hk, rfl⟩⟩

/-- **Dart Stabilizer Formula**: `(stabilizer H (g • e₀)).map H.subtype` equals
`H ⊓ MulAut.conj g • stabilizer G e₀`. -/
theorem stabilizer_restrict_dart (e₀ : T.E) (g : G) :
    (stabilizer H (g • e₀)).map H.subtype = H ⊓ MulAut.conj g • stabilizer G e₀ := by
  rw [map_stabilizer_subgroup_dart, stabilizer_smul_eq_stabilizer_map_conj,
    Subgroup.pointwise_smul_def]; congr 1

/-- **Double-Coset Vertex Fiber Bijection**: `H g G_{x₀} ↦ H • (g • x₀)` is a bijection between
`H \ G / G_{x₀}` and the vertex fiber of `T.quotientSubgroupHom H` over `G • x₀`. -/
noncomputable def vertexFiberEquivDoubleCoset (x₀ : T.V) :
    DoubleCoset.Quotient (H : Set G) (stabilizer G x₀) ≃
      {v : (T.toSerreGraph.quotientGraph H).V //
        (T.quotientSubgroupHom H).mapV v = (T.toSerreGraph.quotientHom G).mapV x₀} :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ ⟨(T.toSerreGraph.quotientHom H).mapV (g • x₀), by simp⟩)
      fun g₁ g₂ hrel ↦ Subtype.ext <| by
        change (T.toSerreGraph.quotientHom H).mapV (g₁ • x₀) =
          (T.toSerreGraph.quotientHom H).mapV (g₂ • x₀)
        rw [SerreGraph.quotientHom_mapV_def, SerreGraph.quotientHom_mapV_def]
        exact Quotient.sound' ((TauCeti.orbitRel_smul_iff_mem_doubleCoset_stabilizer H x₀ g₁ g₂).mpr
          ((TauCeti.doubleCosetMk_eq_mk_iff_mem H (stabilizer G x₀) g₂ g₁).mp
            (Quotient.sound hrel))))
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn' with | h g₁ =>
      induction q₂ using Quotient.inductionOn' with | h g₂ =>
      have hv : (T.toSerreGraph.quotientHom H).mapV (g₁ • x₀) =
          (T.toSerreGraph.quotientHom H).mapV (g₂ • x₀) := congrArg Subtype.val h
      rw [SerreGraph.quotientHom_mapV_def, SerreGraph.quotientHom_mapV_def] at hv
      exact (TauCeti.doubleCosetMk_eq_mk_iff_mem H (stabilizer G x₀) g₂ g₁).mpr
        ((TauCeti.orbitRel_smul_iff_mem_doubleCoset_stabilizer H x₀ g₁ g₂).mp (Quotient.exact' hv)),
     fun ⟨v, hv⟩ ↦ by
      obtain ⟨x, rfl⟩ := T.toSerreGraph.quotientHom_mapV_surjective H v
      rw [quotientSubgroupHom_mapV_mk, eq_comm, SerreGraph.quotientHom_mapV_eq_iff] at hv
      obtain ⟨g, rfl⟩ := hv; exact ⟨DoubleCoset.mk H (stabilizer G x₀) g, rfl⟩⟩

/-- On a double coset `DoubleCoset.mk H (stabilizer G x₀) g`, `T.vertexFiberEquivDoubleCoset H x₀`
yields the `H`-orbit of `g • x₀`. -/
@[simp, grind =] theorem vertexFiberEquivDoubleCoset_mk (x₀ : T.V) (g : G) :
    (T.vertexFiberEquivDoubleCoset H x₀ (DoubleCoset.mk H (stabilizer G x₀) g)).1 =
      (T.toSerreGraph.quotientHom H).mapV (g • x₀) := (rfl)

/-- Representative-based formula for `T.vertexFiberEquivDoubleCoset H x₀` via `q.out`. -/
theorem vertexFiberEquivDoubleCoset_def (x₀ : T.V)
    (q : DoubleCoset.Quotient (H : Set G) (stabilizer G x₀)) :
    (T.vertexFiberEquivDoubleCoset H x₀ q).1 =
      (T.toSerreGraph.quotientHom H).mapV (q.out • x₀) :=
  (congrArg (fun z ↦ (T.vertexFiberEquivDoubleCoset H x₀ z).1) (DoubleCoset.out_eq' q).symm).trans
    (T.vertexFiberEquivDoubleCoset_mk H x₀ q.out)

/-- The inverse of `T.vertexFiberEquivDoubleCoset H x₀` sends the `H`-orbit of `g • x₀` to
`DoubleCoset.mk H (stabilizer G x₀) g`. -/
@[simp, grind =] theorem vertexFiberEquivDoubleCoset_symm_mk_smul (x₀ : T.V) (g : G) :
    (T.vertexFiberEquivDoubleCoset H x₀).symm
        ⟨(T.toSerreGraph.quotientHom H).mapV (g • x₀), by simp⟩ =
      DoubleCoset.mk H (stabilizer G x₀) g :=
  (T.vertexFiberEquivDoubleCoset H x₀).symm_apply_eq.mpr rfl

private theorem quotientToGeomEdge_eq_iff {K : Subgroup G} {e₁ e₂ : T.E} :
    (T.toSerreGraph.quotientGraph K).toGeomEdge ((T.toSerreGraph.quotientHom K).mapE e₁) =
        (T.toSerreGraph.quotientGraph K).toGeomEdge ((T.toSerreGraph.quotientHom K).mapE e₂) ↔
      ∃ k : K, k • T.toGeomEdge e₁ = T.toGeomEdge e₂ := by
  rw [(T.toSerreGraph.quotientGraph K).toGeomEdge_eq_toGeomEdge_iff,
    ← Hom.map_rev, SerreGraph.quotientHom_mapE_eq_iff, SerreGraph.quotientHom_mapE_eq_iff]
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨k⁻¹, ?_⟩; have hk' : (k : G) • e₂ = e₁ := hk
      change (k⁻¹ : G) • T.toGeomEdge e₁ = T.toGeomEdge e₂
      rw [← hk', ← toGeomEdge_smul, inv_smul_smul]
    · refine ⟨k⁻¹, ?_⟩; have hk' : (k : G) • e₂ = T.rev e₁ := hk
      change (k⁻¹ : G) • T.toGeomEdge e₁ = T.toGeomEdge e₂
      rw [← T.toGeomEdge_rev e₁, ← hk', ← toGeomEdge_smul, inv_smul_smul]
  · change (k : G) • T.toGeomEdge e₁ = T.toGeomEdge e₂ at hk
    rcases T.toGeomEdge_eq_toGeomEdge_iff.mp ((toGeomEdge_smul ..).trans hk) with heq | hrev
    · exact .inl ⟨k⁻¹, by change (k⁻¹ : G) • e₂ = e₁; rw [heq, inv_smul_smul]⟩
    · exact .inr ⟨k⁻¹, by change (k⁻¹ : G) • e₂ = T.rev e₁; rw [hrev, ← T.rev_smul, inv_smul_smul]⟩

/-- **Double-Coset Geometric-Edge Fiber Bijection**: `H g G_{e₀} ↦ H • |g • e₀|` is a bijection
from `H \ G / G_{e₀}` onto the geometric-edge fiber of `T.quotientSubgroupHom H` over `|G • e₀|`. -/
noncomputable def geomEdgeFiberEquivDoubleCoset (e₀ : T.E) :
    DoubleCoset.Quotient (H : Set G) (stabilizer G e₀) ≃
      {y : (T.toSerreGraph.quotientGraph H).GeomEdge //
        (T.quotientSubgroupHom H).mapGeomEdge y =
          (T.toSerreGraph.quotientGraph G).toGeomEdge
            ((T.toSerreGraph.quotientHom G).mapE e₀)} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun g ↦ ⟨(T.toSerreGraph.quotientGraph H).toGeomEdge
        ((T.toSerreGraph.quotientHom H).mapE (g • e₀)),
        by rw [quotientSubgroupHom_mapGeomEdge_mk, SerreGraph.quotientHom_mapE_smul]⟩)
      fun g₁ g₂ hrel ↦ Subtype.ext <| by
        have hmem : g₁ ∈ DoubleCoset.doubleCoset g₂ (H : Set G) (stabilizer G (T.toGeomEdge e₀)) :=
          (stabilizer_toGeomEdge e₀).symm ▸
            (TauCeti.doubleCosetMk_eq_mk_iff_mem H (stabilizer G e₀) g₂ g₁).mp (Quotient.sound hrel)
        obtain ⟨h, hh⟩ := mem_orbit_iff.mp <| orbitRel_apply.mp <|
          (TauCeti.orbitRel_smul_iff_mem_doubleCoset_stabilizer H (T.toGeomEdge e₀) g₁ g₂).mpr hmem
        exact (quotientToGeomEdge_eq_iff T).mpr ⟨h⁻¹, by
          rw [toGeomEdge_smul, toGeomEdge_smul, ← hh, inv_smul_smul]⟩)
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn' with | h g₁ =>
      induction q₂ using Quotient.inductionOn' with | h g₂ =>
      obtain ⟨k, hk⟩ := (quotientToGeomEdge_eq_iff T).mp (congrArg Subtype.val h)
      have horb : orbitRel H T.GeomEdge (g₁ • T.toGeomEdge e₀) (g₂ • T.toGeomEdge e₀) :=
        orbitRel_apply.mpr <| mem_orbit_iff.mpr
          ⟨k⁻¹, by rw [← toGeomEdge_smul, ← toGeomEdge_smul, ← hk, inv_smul_smul]⟩
      have hmem :=
        (TauCeti.orbitRel_smul_iff_mem_doubleCoset_stabilizer H (T.toGeomEdge e₀) g₁ g₂).mp horb
      rw [stabilizer_toGeomEdge] at hmem
      exact (TauCeti.doubleCosetMk_eq_mk_iff_mem H (stabilizer G e₀) g₂ g₁).mpr hmem,
     fun ⟨y, hy⟩ ↦ by
      obtain ⟨d, rfl⟩ := (T.toSerreGraph.quotientGraph H).toGeomEdge_surjective y
      obtain ⟨e, rfl⟩ := T.toSerreGraph.quotientHom_mapE_surjective H d
      rw [quotientSubgroupHom_mapGeomEdge_mk] at hy
      have ⟨g, hg⟩ : ∃ g : G, g • T.toGeomEdge e = T.toGeomEdge e₀ := by
        rcases (T.toSerreGraph.quotientGraph G).toGeomEdge_eq_toGeomEdge_iff.mp hy with h1 | h2
        · obtain ⟨g, hg⟩ := (T.toSerreGraph.quotientHom_mapE_eq_iff G).mp h1
          exact ⟨g⁻¹, by rw [← hg, ← toGeomEdge_smul, inv_smul_smul]⟩
        · rw [← Hom.map_rev] at h2
          obtain ⟨g, hg⟩ := (T.toSerreGraph.quotientHom_mapE_eq_iff G).mp h2
          exact ⟨g⁻¹, by rw [← T.toGeomEdge_rev e, ← hg, ← toGeomEdge_smul, inv_smul_smul]⟩
      exact ⟨DoubleCoset.mk H (stabilizer G e₀) g⁻¹, Subtype.ext <|
        (quotientToGeomEdge_eq_iff T).mpr
          ⟨1, by rw [one_smul, toGeomEdge_smul, ← hg, inv_smul_smul]⟩⟩⟩

/-- On a double coset `DoubleCoset.mk H (stabilizer G e₀) g`,
`T.geomEdgeFiberEquivDoubleCoset H e₀` yields the geometric edge of `H • (g • e₀)`. -/
@[simp, grind =] theorem geomEdgeFiberEquivDoubleCoset_mk (e₀ : T.E) (g : G) :
    (T.geomEdgeFiberEquivDoubleCoset H e₀ (DoubleCoset.mk H (stabilizer G e₀) g)).1 =
      (T.toSerreGraph.quotientGraph H).toGeomEdge
        ((T.toSerreGraph.quotientHom H).mapE (g • e₀)) := (rfl)

/-- Representative-based formula for `T.geomEdgeFiberEquivDoubleCoset H e₀` via `q.out`. -/
theorem geomEdgeFiberEquivDoubleCoset_def (e₀ : T.E)
    (q : DoubleCoset.Quotient (H : Set G) (stabilizer G e₀)) :
    (T.geomEdgeFiberEquivDoubleCoset H e₀ q).1 =
      (T.toSerreGraph.quotientGraph H).toGeomEdge
        ((T.toSerreGraph.quotientHom H).mapE (q.out • e₀)) :=
  (congrArg (fun z ↦ (T.geomEdgeFiberEquivDoubleCoset H e₀ z).1) (DoubleCoset.out_eq' q).symm).trans
    (T.geomEdgeFiberEquivDoubleCoset_mk H e₀ q.out)

/-- The inverse of `T.geomEdgeFiberEquivDoubleCoset H e₀` sends the quotient geometric edge of
`g • e₀` to `DoubleCoset.mk H (stabilizer G e₀) g`. -/
@[simp, grind =] theorem geomEdgeFiberEquivDoubleCoset_symm_mk_smul (e₀ : T.E) (g : G) :
    (T.geomEdgeFiberEquivDoubleCoset H e₀).symm
        ⟨(T.toSerreGraph.quotientGraph H).toGeomEdge
          ((T.toSerreGraph.quotientHom H).mapE (g • e₀)),
          by rw [quotientSubgroupHom_mapGeomEdge_mk, SerreGraph.quotientHom_mapE_smul]⟩ =
      DoubleCoset.mk H (stabilizer G e₀) g :=
  (T.geomEdgeFiberEquivDoubleCoset H e₀).symm_apply_eq.mpr rfl

end DoubleCosetFibers

/-! ### Free-intersection subgroup theorem -/

section FreeIntersection
variable {G : Type w} [Group G] (T : GTree.{u, v} G)

/-- **Free-Intersection Subgroup Theorem**: if `H ≤ G` meets every vertex stabilizer of `T`
trivially (`H ⊓ stabilizer G x = ⊥`), then `H` acts freely on `T.V` and hence is a free group. -/
theorem isFreeGroup_subgroup_of_inf_stabilizer_eq_bot (H : Subgroup G)
    (h : ∀ x : T.V, H ⊓ stabilizer G x = ⊥) : IsFreeGroup H := by
  have hfree : ∀ (k : H) (x : T.V), k • x = x → k = 1 := fun k x hkx ↦
    Subtype.ext <| Subgroup.mem_bot.mp <| h x ▸ (⟨k.2, hkx⟩ : (k : G) ∈ H ⊓ stabilizer G x)
  obtain ⟨_, _, _, ⟨e⟩⟩ := T.toSerreGraph.exists_freeGroupEquiv_of_free H T.isTree hfree
  exact (FreeGroupBasis.ofRepr e).isFreeGroup

/-- If every vertex stabilizer of `T` is torsion (`IsMulTorsion`) and `H ≤ G` is
`IsMulTorsionFree`, then `H` is a free group. -/
theorem isFreeGroup_subgroup_of_torsion_stabilizer (H : Subgroup G) [IsMulTorsionFree H]
    (htor : ∀ x : T.V, IsMulTorsion (stabilizer G x)) : IsFreeGroup H :=
  T.isFreeGroup_subgroup_of_inf_stabilizer_eq_bot H fun x ↦ eq_bot_iff.mpr fun g ⟨hgH, hgx⟩ ↦
    Subgroup.mem_bot.mpr <| by
      have hG : IsOfFinOrder g := Submonoid.isOfFinOrder_coe.mpr (htor x ⟨g, hgx⟩)
      exact congrArg Subtype.val
        (Submonoid.isOfFinOrder_coe.mp hG : IsOfFinOrder (⟨g, hgH⟩ : H)).eq_one'

/-- If every vertex stabilizer of `T` is finite and `H ≤ G` is `IsMulTorsionFree`, then `H` is a
free group. -/
theorem isFreeGroup_subgroup_of_finite_stabilizer [∀ x : T.V, Finite (stabilizer G x)]
    (H : Subgroup G) [IsMulTorsionFree H] : IsFreeGroup H :=
  T.isFreeGroup_subgroup_of_torsion_stabilizer H fun x z ↦
    @isOfFinOrder_of_finite (stabilizer G x) _ _ z

end FreeIntersection
end GTree

/-! ### Bass–Serre stabilizer helpers, free-kernel corollary, and `π₁Tree` splitting -/

namespace GraphOfGroups
section BassSerreStabilizerHelpers
variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V)

/-- Agreement of vertex stabilizers on `𝔸.bassSerreGTree a` and `𝔸.bassSerrePathGraph a`. -/
protected theorem mem_stabilizer_bassSerreGTree_vertex_iff (x : (𝔸.bassSerreGTree a).V)
    (γ : π₁ 𝔸 a) : γ ∈ MulAction.stabilizer (π₁ 𝔸 a) x ↔
      γ ∈ @MulAction.stabilizer (π₁ 𝔸 a) (𝔸.bassSerrePathGraph a).V _
        (𝔸.instMulActionBassSerreVertex a) x :=
  Iff.of_eq (congrArg (· = (x : (𝔸.bassSerrePathGraph a).V)) (𝔸.bassSerreToAut_smul_vertex a γ x))

/-- Agreement of dart stabilizers on `𝔸.bassSerreGTree a` and `𝔸.bassSerrePathGraph a`. -/
protected theorem mem_stabilizer_bassSerreGTree_dart_iff (d : (𝔸.bassSerreGTree a).E)
    (γ : π₁ 𝔸 a) : γ ∈ MulAction.stabilizer (π₁ 𝔸 a) d ↔
      γ ∈ @MulAction.stabilizer (π₁ 𝔸 a) (𝔸.bassSerrePathGraph a).E _
        (𝔸.instMulActionBassSerreDart a) d :=
  Iff.of_eq (congrArg (· = (d : (𝔸.bassSerrePathGraph a).E)) (𝔸.bassSerreToAut_smul_dart a γ d))

/-- Every element stabilizing a vertex `x` of `𝔸.bassSerreGTree a` lies in `π₁.vertexHom p`. -/
protected theorem exists_vertexHom_of_mem_stabilizer_bassSerreGTree {x : (𝔸.bassSerreGTree a).V}
    {γ : π₁ 𝔸 a} (hγ : γ ∈ MulAction.stabilizer (π₁ 𝔸 a) x) :
    ∃ (v : Γ.V) (p : 𝔸.Path ⟨a⟩ ⟨v⟩) (u : 𝔸.vertexGroup v),
      (𝔸.bassSerrePathProj a).mapV x = v ∧ γ = π₁.vertexHom p u := by
  have hall : ∀ x₁ : (𝔸.bassSerrePathGraph a).V,
      γ ∈ @MulAction.stabilizer (π₁ 𝔸 a) (𝔸.bassSerrePathGraph a).V _
        (𝔸.instMulActionBassSerreVertex a) x₁ →
      ∃ (v : Γ.V) (p : 𝔸.Path ⟨a⟩ ⟨v⟩) (u : 𝔸.vertexGroup v),
        (𝔸.bassSerrePathProj a).mapV x₁ = v ∧ γ = π₁.vertexHom p u := fun x₁ hx₁ ↦ by
    induction x₁ using 𝔸.bassSerreVertex_induction_on a with | @h v p =>
    obtain ⟨u, rfl⟩ := (𝔸.stabilizer_bassSerreVertexMk a p) ▸ hx₁
    exact ⟨v, p, u, 𝔸.bassSerreProj_mapV_mk a p, rfl⟩
  exact hall x ((𝔸.mem_stabilizer_bassSerreGTree_vertex_iff a x γ).mp hγ)

/-- Every element stabilizing a dart `d` of `𝔸.bassSerreGTree a` lies in `π₁.edgeHom e p`. -/
protected theorem exists_edgeHom_of_mem_stabilizer_bassSerreGTree {d : (𝔸.bassSerreGTree a).E}
    {γ : π₁ 𝔸 a} (hγ : γ ∈ MulAction.stabilizer (π₁ 𝔸 a) d) :
    ∃ (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)),
      γ = π₁.edgeHom e p c := by
  have hall : ∀ d₁ : (𝔸.bassSerrePathGraph a).E,
      γ ∈ @MulAction.stabilizer (π₁ 𝔸 a) (𝔸.bassSerrePathGraph a).E _
        (𝔸.instMulActionBassSerreDart a) d₁ →
      ∃ (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)),
        γ = π₁.edgeHom e p c := fun d₁ hd₁ ↦ by
    induction d₁ using 𝔸.bassSerreDart_induction_on a with | h e p =>
    obtain ⟨c, rfl⟩ := (𝔸.stabilizer_bassSerreDartMk a e p) ▸ hd₁; exact ⟨e, p, c, rfl⟩
  exact hall d ((𝔸.mem_stabilizer_bassSerreGTree_dart_iff a d γ).mp hγ)

/-- Two vertices of `𝔸.bassSerreGTree a` lie in the same `π₁(𝔸, a)`-orbit if and only if they
project to the same vertex of `Γ`. -/
theorem orbit_bassSerreGTree_vertex_eq_iff (x y : (𝔸.bassSerreGTree a).V) :
    (∃ γ : π₁ 𝔸 a, γ • x = y) ↔ (𝔸.bassSerrePathProj a).mapV x = (𝔸.bassSerrePathProj a).mapV y :=
  (exists_congr fun γ ↦ Iff.of_eq
    (congrArg (· = (y : (𝔸.bassSerrePathGraph a).V)) (𝔸.bassSerreToAut_smul_vertex a γ x))).trans
    (𝔸.orbit_bassSerreVertex_eq_iff a x y)

/-- Two darts of `𝔸.bassSerreGTree a` lie in the same `π₁(𝔸, a)`-orbit if and only if they project
to the same dart of `Γ`. -/
theorem orbit_bassSerreGTree_dart_eq_iff (d₁ d₂ : (𝔸.bassSerreGTree a).E) :
    (∃ γ : π₁ 𝔸 a, γ • d₁ = d₂) ↔
      (𝔸.bassSerrePathProj a).mapE d₁ = (𝔸.bassSerrePathProj a).mapE d₂ :=
  (exists_congr fun γ ↦ Iff.of_eq
    (congrArg (· = (d₂ : (𝔸.bassSerrePathGraph a).E)) (𝔸.bassSerreToAut_smul_dart a γ d₁))).trans
    (𝔸.orbit_bassSerreDart_eq_iff a d₁ d₂)

end BassSerreStabilizerHelpers

namespace π₁Tree
section FreeKernelAndSplitting
variable {Γ : SerreGraph.{u, v}}

/-- **Free-Kernel Theorem for Graphs of Groups**: over any spanning tree `T₀` of `Γ`, if
`φ : π₁Tree 𝔸 T₀.darts →* Q` is injective on every vertex group along `π₁Tree.of T₀.darts v`,
then `φ.ker` is a free group. -/
theorem isFreeGroup_ker_of_injective_of (T₀ : Γ.SpanningTree) (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    {Q : Type*} [Group Q] (φ : π₁Tree 𝔸 T₀.darts →* Q)
    (hinj : ∀ v : Γ.V, Function.Injective (φ.comp (of T₀.darts v))) : IsFreeGroup φ.ker := by
  obtain ⟨a⟩ := (Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T₀⟩)).1
  let e := T₀.π₁Equivπ₁Tree a 𝔸
  refine ((𝔸.bassSerreGTree a).congrGroup e).isFreeGroup_subgroup_of_inf_stabilizer_eq_bot φ.ker
    fun z ↦ eq_bot_iff.mpr fun γ ⟨hker, hstab⟩ ↦ Subgroup.mem_bot.mpr ?_
  let z₀ : (𝔸.bassSerreGTree a).V := z
  obtain ⟨δ, hδ, rfl⟩ := Subgroup.mem_map.mp
    (GTree.stabilizer_congrGroup_vertex (𝔸.bassSerreGTree a) e z₀ ▸ hstab)
  obtain ⟨v, p, u, -, rfl⟩ := 𝔸.exists_vertexHom_of_mem_stabilizer_bassSerreGTree a hδ
  have hφ : φ (p.toπ₁Tree T₀.darts * of T₀.darts v u * (p.toπ₁Tree T₀.darts)⁻¹) = 1 :=
    (T₀.π₁Equivπ₁Tree_vertexHom a 𝔸 p u) ▸ (hker : φ (e (π₁.vertexHom p u)) = 1)
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at hφ
  have hu1 : u = 1 := hinj v (by simpa only [MonoidHom.comp_apply, map_one] using hφ)
  rw [hu1, map_one, map_one]

/-- **Free-Product Splitting of `π₁Tree` for Trivial Edge Groups**: when every edge group of `𝔸` is
a subsingleton, an orientation `O` of `Γ` and a reversal-closed dart set `T` induce an explicit
isomorphism `π₁Tree 𝔸 T ≃* (CoprodI 𝔸.vertexGroup) ∗ FreeGroup ↥(O \ T)`. -/
noncomputable def equivCoprodIFreeGroup (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    [∀ y : Γ.GeomEdge, Subsingleton (𝔸.edgeGroup y)] {O T : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) :
    π₁Tree 𝔸 T ≃* Monoid.Coprod (Monoid.CoprodI 𝔸.vertexGroup) (FreeGroup ↥(O \ T)) :=
  MonoidHom.toMulEquiv
    (lift (fun v ↦ Monoid.Coprod.inl.comp (Monoid.CoprodI.of (M := 𝔸.vertexGroup) (i := v)))
      (fun e ↦ Monoid.Coprod.inr (toFreeGroup 𝔸 hO hT (edge T e)))
      (fun _ he ↦ by rw [edge_eq_one he, map_one, map_one])
      (fun e ↦ by rw [edge_rev, map_inv, map_inv])
      (fun _ c ↦ by
        rw [Subsingleton.elim c 1, map_one, map_one, map_one, map_one, mul_one, mul_inv_cancel]))
    (Monoid.Coprod.lift (Monoid.CoprodI.lift fun v ↦ of T v) (freeGroupSection 𝔸 O T))
    (hom_ext (fun _ ↦ MonoidHom.ext fun _ ↦ by simp) fun e ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, lift_edge, Monoid.Coprod.lift_apply_inr]
      by_cases he : e ∈ O \ T; · simp [toFreeGroup_edge_of_mem 𝔸 hO hT he]
      by_cases hr : Γ.rev e ∈ O \ T; · simp [toFreeGroup_edge_of_rev_mem 𝔸 hO hT hr]
      have heT : e ∈ T := by
        by_cases heO : e ∈ O; · exact Classical.not_not.mp fun h ↦ he ⟨heO, h⟩
        · simpa using hT _ (Classical.not_not.mp fun h ↦ hr ⟨(hO.mem_rev_iff Γ e).mpr heO, h⟩)
      rw [edge_eq_one heT, map_one, map_one])
    (Monoid.Coprod.hom_ext (Monoid.CoprodI.ext_hom _ _ fun _ ↦ MonoidHom.ext fun _ ↦ by simp)
      (FreeGroup.ext_hom _ _ fun x ↦ by simp [toFreeGroup_edge_of_mem 𝔸 hO hT x.2]))

section SplittingSimp
variable (𝔸 : GraphOfGroups.{u, v, w, x} Γ) [∀ y : Γ.GeomEdge, Subsingleton (𝔸.edgeGroup y)]
  {O T : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T)

/-- On a vertex-group generator `π₁Tree.of T v g`, `equivCoprodIFreeGroup 𝔸 hO hT` maps to
`Monoid.Coprod.inl (Monoid.CoprodI.of g)`. -/
@[simp, grind =] theorem equivCoprodIFreeGroup_of (v : Γ.V) (g : 𝔸.vertexGroup v) :
    equivCoprodIFreeGroup 𝔸 hO hT (of T v g) =
      Monoid.Coprod.inl (Monoid.CoprodI.of (M := 𝔸.vertexGroup) (i := v) g) := lift_of ..

/-- On an oriented off-tree dart `e ∈ O \ T`, `equivCoprodIFreeGroup 𝔸 hO hT` maps `edge T e` to
`Monoid.Coprod.inr (FreeGroup.of ⟨e, he⟩)`. -/
@[simp, grind =] theorem equivCoprodIFreeGroup_edge_of_mem {e : Γ.E} (he : e ∈ O \ T) :
    equivCoprodIFreeGroup 𝔸 hO hT (edge T e) = Monoid.Coprod.inr (FreeGroup.of ⟨e, he⟩) := by
  simp [equivCoprodIFreeGroup, toFreeGroup_edge_of_mem 𝔸 hO hT he]

/-- The inverse of `equivCoprodIFreeGroup 𝔸 hO hT` sends a vertex-group generator in the left
coproduct factor to `π₁Tree.of T v g`. -/
@[simp, grind =] theorem equivCoprodIFreeGroup_symm_inl_of (v : Γ.V) (g : 𝔸.vertexGroup v) :
    (equivCoprodIFreeGroup 𝔸 hO hT).symm
        (Monoid.Coprod.inl (Monoid.CoprodI.of (M := 𝔸.vertexGroup) (i := v) g)) =
      of T v g := by simp [equivCoprodIFreeGroup]

/-- The inverse of `equivCoprodIFreeGroup 𝔸 hO hT` sends a free-group generator `x : ↥(O \ T)` in
the right coproduct factor to `π₁Tree.edge T x.1`. -/
@[simp, grind =] theorem equivCoprodIFreeGroup_symm_inr_of (x : ↥(O \ T)) :
    (equivCoprodIFreeGroup 𝔸 hO hT).symm (Monoid.Coprod.inr (FreeGroup.of x)) = edge T x.1 := by
  simp [equivCoprodIFreeGroup]

end SplittingSimp
end FreeKernelAndSplitting
end π₁Tree
end GraphOfGroups

/-! ### Kurosh's subgroup theorem on `G`-trees with trivial dart stabilizers -/

namespace GTree
section KuroshGTree
variable {G : Type w} [Group G] (T : GTree.{u, v} G)

private theorem subsingleton_edgeGroup_quotient_restrict
    (htriv : ∀ e : T.E, MulAction.stabilizer G e = ⊥) (H : Subgroup G)
    {T_H : (T.toSerreGraph.quotientGraph H).SpanningTree}
    (L : SerreGraph.QuotientLift T.toSerreGraph H T_H)
    (y : (T.toSerreGraph.quotientGraph H).GeomEdge) :
    Subsingleton (L.quotientGraphOfGroups.edgeGroup y) := by
  obtain ⟨d, rfl⟩ := (T.toSerreGraph.quotientGraph H).toGeomEdge_surjective y
  refine ⟨fun a b ↦ Subtype.ext <| Subtype.ext ?_⟩
  have hset : (L.edgeStabilizer ((T.toSerreGraph.quotientGraph H).toGeomEdge d) : Set H) =
      (MulAction.stabilizer H (L.liftDart d) : Set H) :=
    congrArg SetLike.coe (L.edgeStabilizer_toGeomEdge d)
  have haH : a.1 ∈ MulAction.stabilizer H (L.liftDart d) := SetLike.mem_coe.mp (hset ▸ a.2)
  have hbH : b.1 ∈ MulAction.stabilizer H (L.liftDart d) := SetLike.mem_coe.mp (hset ▸ b.2)
  have ha : a.1.1 ∈ MulAction.stabilizer G (L.liftDart d) := haH
  have hb : b.1.1 ∈ MulAction.stabilizer G (L.liftDart d) := hbH
  rw [htriv (L.liftDart d), Subgroup.mem_bot] at ha hb; exact ha.trans hb.symm

/-- **Kurosh's Subgroup Theorem on `G`-Trees**: if every dart stabilizer of `T` in `G` is trivial,
then for every `H ≤ G`, spanning tree `T_H`, orientation `O_H` of `T.toSerreGraph.quotientGraph H`,
and `L : QuotientLift T.toSerreGraph H T_H`, `H` splits as a free product of vertex stabilizers and
`FreeGroup ↥(O_H \ T_H.darts)`. -/
noncomputable def kuroshSubgroupEquiv (htriv : ∀ e : T.E, MulAction.stabilizer G e = ⊥)
    (H : Subgroup G) {T_H : (T.toSerreGraph.quotientGraph H).SpanningTree}
    {O_H : Set (T.toSerreGraph.quotientGraph H).E}
    (hO_H : (T.toSerreGraph.quotientGraph H).IsOrientation O_H)
    (L : SerreGraph.QuotientLift T.toSerreGraph H T_H) :
    H ≃* Monoid.Coprod
      (Monoid.CoprodI fun v : (T.toSerreGraph.quotientGraph H).V ↦
        ↥(MulAction.stabilizer H (L.liftV v)))
      (FreeGroup ↥(O_H \ T_H.darts)) :=
  have : ∀ y, Subsingleton (L.quotientGraphOfGroups.edgeGroup y) :=
    subsingleton_edgeGroup_quotient_restrict T htriv H L
  (L.π₁TreeEquiv T.isTree).symm.trans
    (GraphOfGroups.π₁Tree.equivCoprodIFreeGroup L.quotientGraphOfGroups hO_H T_H.rev_mem)

/-- The inverse of `T.kuroshSubgroupEquiv htriv H hO_H L` embeds each lifted vertex-stabilizer
element `k` into `H` via subtype coercion. -/
@[simp, grind =] theorem kuroshSubgroupEquiv_symm_inl_of
    (htriv : ∀ e : T.E, MulAction.stabilizer G e = ⊥) (H : Subgroup G)
    {T_H : (T.toSerreGraph.quotientGraph H).SpanningTree}
    {O_H : Set (T.toSerreGraph.quotientGraph H).E}
    (hO_H : (T.toSerreGraph.quotientGraph H).IsOrientation O_H)
    (L : SerreGraph.QuotientLift T.toSerreGraph H T_H)
    (v : (T.toSerreGraph.quotientGraph H).V) (k : MulAction.stabilizer H (L.liftV v)) :
    (T.kuroshSubgroupEquiv htriv H hO_H L).symm (Monoid.Coprod.inl (Monoid.CoprodI.of k)) = k.1 :=
  have : ∀ y, Subsingleton (L.quotientGraphOfGroups.edgeGroup y) :=
    subsingleton_edgeGroup_quotient_restrict T htriv H L
  let k' : L.quotientGraphOfGroups.vertexGroup v := k
  (congrArg (L.π₁TreeEquiv T.isTree)
    (GraphOfGroups.π₁Tree.equivCoprodIFreeGroup_symm_inl_of L.quotientGraphOfGroups hO_H
      T_H.rev_mem v k')).trans (L.π₁TreeEquiv_of T.isTree v k')

/-- The inverse of `T.kuroshSubgroupEquiv htriv H hO_H L` sends a free-group generator
`d : ↥(O_H \ T_H.darts)` to `(L.γ (rev d.1))⁻¹ * L.γ d.1`. -/
@[simp, grind =] theorem kuroshSubgroupEquiv_symm_inr_of
    (htriv : ∀ e : T.E, MulAction.stabilizer G e = ⊥) (H : Subgroup G)
    {T_H : (T.toSerreGraph.quotientGraph H).SpanningTree}
    {O_H : Set (T.toSerreGraph.quotientGraph H).E}
    (hO_H : (T.toSerreGraph.quotientGraph H).IsOrientation O_H)
    (L : SerreGraph.QuotientLift T.toSerreGraph H T_H) (d : ↥(O_H \ T_H.darts)) :
    (T.kuroshSubgroupEquiv htriv H hO_H L).symm (Monoid.Coprod.inr (FreeGroup.of d)) =
      (L.γ ((T.toSerreGraph.quotientGraph H).rev d.1))⁻¹ * L.γ d.1 :=
  have : ∀ y, Subsingleton (L.quotientGraphOfGroups.edgeGroup y) :=
    subsingleton_edgeGroup_quotient_restrict T htriv H L
  (congrArg (L.π₁TreeEquiv T.isTree)
    (GraphOfGroups.π₁Tree.equivCoprodIFreeGroup_symm_inr_of L.quotientGraphOfGroups hO_H
      T_H.rev_mem d)).trans (L.π₁TreeEquiv_edge T.isTree d.1)

end KuroshGTree
end GTree
end TauCeti

/-! ### Bipartite star `G`-tree and Kurosh's subgroup theorem for `Monoid.CoprodI` -/

namespace Monoid.CoprodI
open TauCeti

private noncomputable def equivSubtypeOfSubsingleton {J : Type u} (M : J → Type w)
    [∀ j, Group (M j)] (P : J → Prop) (hsub : ∀ j, ¬ P j → Subsingleton (M j)) :
    CoprodI M ≃* CoprodI (fun s : {j : J // P j} ↦ M s.1) := by
  classical
  let f : ∀ j, M j →* CoprodI (fun s : {j : J // P j} ↦ M s.1) := fun j ↦
    if hj : P j then CoprodI.of (M := fun s : {j : J // P j} ↦ M s.1) (i := ⟨j, hj⟩) else 1
  exact MonoidHom.toMulEquiv (CoprodI.lift f) (CoprodI.lift fun s ↦ CoprodI.of (M := M) (i := s.1))
    (CoprodI.ext_hom _ _ fun j ↦ MonoidHom.ext fun x ↦ by
      by_cases hj : P j; · simp [f, hj]
      have := hsub j hj; rw [Subsingleton.elim x 1, map_one, map_one])
    (CoprodI.ext_hom _ _ fun s ↦ MonoidHom.ext fun _ ↦ by simp [f, s.2])

section StarBassSerreTree
variable {I : Type u} (G : I → Type w) [∀ i, Group (G i)]

/-- Bipartite star Serre graph on `Option I` with center `none` and outer vertices `some i`. -/
@[expose] def starSerreGraph (I : Type u) : SerreGraph.{u, u} :=
  ⟨Option I, I × Bool, fun d ↦ if d.2 then some d.1 else none, fun d ↦ (d.1, !d.2),
   fun d ↦ Prod.ext rfl (Bool.not_not d.2), fun d h ↦ Bool.not_ne_self d.2 (congrArg Prod.snd h)⟩

private theorem star_reduced_two_step {a b c : (starSerreGraph I).V}
    (e : a ⟶ b) (f : b ⟶ c) (hne : f.1 ≠ (starSerreGraph I).rev e.1) :
    b = none ∧ a ≠ none ∧ c ≠ none ∧ a ≠ c := by
  rcases e with ⟨⟨i, bi⟩, hse, hte⟩; rcases f with ⟨⟨j, bj⟩, hsf, htf⟩
  cases bi <;> cases bj <;> dsimp [starSerreGraph, SerreGraph.tgt] at hse hte hsf htf hne
  · exact (Option.some_ne_none i (hte.trans hsf.symm)).elim
  · cases Option.some.inj (hte.trans hsf.symm); exact (hne rfl).elim
  · refine ⟨hte.symm, hse ▸ Option.some_ne_none i, htf ▸ Option.some_ne_none j, fun hac ↦ hne ?_⟩
    cases Option.some.inj (hse.trans (hac.trans htf.symm)); rfl
  · exact (Option.some_ne_none j (hsf.trans hte.symm)).elim

/-- The bipartite star Serre graph `starSerreGraph I` is unconditionally a Serre tree. -/
theorem starSerreGraph_isTree (I : Type u) : (starSerreGraph I).IsTree := by
  refine (starSerreGraph I).isTree_iff.mpr ⟨(starSerreGraph I).connected_iff.mpr ⟨⟨none⟩,
    (starSerreGraph I).preconnected_of_forall_nonempty_path none fun
      | none => ⟨.nil⟩
      | some i => ⟨((starSerreGraph I).dart (i, false)).toPath⟩⟩, ?_⟩
  rw [(starSerreGraph I).isAcyclic_iff]; intro u p hp
  rcases p with _ | @⟨b, _, q, f⟩; · rfl
  exfalso; rcases q with _ | @⟨c, _, r, e⟩
  · rcases f with ⟨⟨_, _ | _⟩, hs, ht⟩ <;> dsimp [starSerreGraph, SerreGraph.tgt] at hs ht
    · exact Option.some_ne_none _ (ht.trans hs.symm)
    · exact Option.some_ne_none _ (hs.trans ht.symm)
  · have h1 := (SerreGraph.Path.isReduced_cons_cons (starSerreGraph I) r e f).mp hp
    obtain ⟨rfl, hc, _, hcu⟩ := star_reduced_two_step e f h1.2
    rcases r with _ | @⟨_, _, s, g⟩; · exact hcu rfl
    · exact hc (star_reduced_two_step g e
        ((SerreGraph.Path.isReduced_cons_cons (starSerreGraph I) s g e).mp h1.1).2).1

/-- Star graph of groups over `starSerreGraph I` with central vertex group `PUnit`, outer vertex
groups `G i`, and trivial edge groups `PUnit`. -/
@[expose] def starGraphOfGroups {I : Type u} (G : I → Type w) [instG : ∀ i, Group (G i)] :
    GraphOfGroups.{u, u, w, 0} (starSerreGraph I) where
  vertexGroup v := Option.elim v PUnit.{w + 1} G
  instGroupVertexGroup v := Option.rec (motive := fun v ↦ Group (Option.elim v PUnit.{w + 1} G))
    (inferInstanceAs (Group PUnit.{w + 1})) instG v
  edgeGroup _ := PUnit.{1}
  ω _ := 1
  ω_injective _ := Function.injective_of_subsingleton _

private def starVertexToCoprodI :
    ∀ v : (starSerreGraph I).V, (starGraphOfGroups G).vertexGroup v →* CoprodI G :=
  fun v ↦ Option.casesOn v 1 fun i ↦ CoprodI.of (M := G) (i := i)

private theorem starVertexToCoprodI_rel (d : (starSerreGraph I).E)
    (c : (starGraphOfGroups G).edgeGroup ((starSerreGraph I).toGeomEdge d)) :
    (1 : CoprodI G) * starVertexToCoprodI G ((starSerreGraph I).tgt d)
        ((starGraphOfGroups G).ω d c) * (1 : CoprodI G)⁻¹ =
      starVertexToCoprodI G ((starSerreGraph I).src d) ((starGraphOfGroups G).α d c) := by
  cases (c : PUnit.{1})
  have hω : (starGraphOfGroups G).ω d PUnit.unit = 1 := map_one _
  have hα : (starGraphOfGroups G).α d PUnit.unit = 1 := map_one _
  rw [hω, hα, map_one, map_one, mul_one, inv_one, mul_one]

/-- Canonical group isomorphism `π₁Tree (starGraphOfGroups G) Set.univ ≃* CoprodI G`. -/
noncomputable def starπ₁TreeEquivCoprodI :
    GraphOfGroups.π₁Tree (starGraphOfGroups G) Set.univ ≃* CoprodI G := by
  let toC : GraphOfGroups.π₁Tree (starGraphOfGroups G) Set.univ →* CoprodI G :=
    GraphOfGroups.π₁Tree.lift (starVertexToCoprodI G) (fun _ ↦ 1) (fun _ _ ↦ rfl)
      (fun _ ↦ inv_one.symm) (starVertexToCoprodI_rel G)
  let fam : ∀ j : I, G j →* GraphOfGroups.π₁Tree (starGraphOfGroups G) Set.univ := fun j ↦
    GraphOfGroups.π₁Tree.of (𝔸 := starGraphOfGroups G) Set.univ (some j : (starSerreGraph I).V)
  let ofC := CoprodI.lift fam
  refine MonoidHom.toMulEquiv toC ofC
    (GraphOfGroups.π₁Tree.hom_ext (fun v ↦ MonoidHom.ext fun g ↦ ?_) fun _ ↦ by simp [toC, ofC])
    (CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun g ↦ ?_)
  · change ofC (toC (GraphOfGroups.π₁Tree.of Set.univ v g)) = GraphOfGroups.π₁Tree.of Set.univ v g
    rw [show toC (GraphOfGroups.π₁Tree.of Set.univ v g) = starVertexToCoprodI G v g from
      GraphOfGroups.π₁Tree.lift_of ..]
    let b₀ : (starSerreGraph I).V := none
    have hnone : ∀ u : (starGraphOfGroups G).vertexGroup b₀, ofC (starVertexToCoprodI G b₀ u) =
        GraphOfGroups.π₁Tree.of (𝔸 := starGraphOfGroups G) Set.univ b₀ u := fun u ↦ by
      have hu : u = 1 := @Subsingleton.elim PUnit.{w + 1} inferInstance u 1
      rw [hu, map_one, map_one, map_one]
    exact Option.casesOn (motive := fun w : (starSerreGraph I).V ↦
      ∀ u : (starGraphOfGroups G).vertexGroup w, ofC (starVertexToCoprodI G w u) =
        GraphOfGroups.π₁Tree.of (𝔸 := starGraphOfGroups G) Set.univ w u) v hnone
      (fun _ u ↦ CoprodI.lift_of fam u) g
  · change toC (ofC (CoprodI.of (M := G) (i := i) g)) = CoprodI.of (M := G) (i := i) g
    rw [show ofC (CoprodI.of (M := G) (i := i) g) = fam i g from CoprodI.lift_of fam g]
    exact GraphOfGroups.π₁Tree.lift_of ..

/-- On an outer vertex generator `some i`, `starπ₁TreeEquivCoprodI G` sends `π₁Tree.of` to
`CoprodI.of (i := i)`. -/
@[simp, grind =] theorem starπ₁TreeEquivCoprodI_of_some (i : I) (g : G i) :
    starπ₁TreeEquivCoprodI G (GraphOfGroups.π₁Tree.of (𝔸 := starGraphOfGroups G) Set.univ
      (some i : (starSerreGraph I).V) g) = CoprodI.of (M := G) (i := i) g :=
  GraphOfGroups.π₁Tree.lift_of ..

/-- On the central vertex `none`, `starπ₁TreeEquivCoprodI G` sends `π₁Tree.of` to `1`. -/
@[simp, grind =] theorem starπ₁TreeEquivCoprodI_of_none (u : PUnit.{w + 1}) :
    starπ₁TreeEquivCoprodI G (GraphOfGroups.π₁Tree.of (𝔸 := starGraphOfGroups G) Set.univ
      (none : (starSerreGraph I).V) u) = 1 := GraphOfGroups.π₁Tree.lift_of ..

/-- The inverse of `starπ₁TreeEquivCoprodI G` sends `CoprodI.of (i := i) g` to the outer vertex
generator at `some i`. -/
@[simp, grind =] theorem starπ₁TreeEquivCoprodI_symm_of (i : I) (g : G i) :
    (starπ₁TreeEquivCoprodI G).symm (CoprodI.of (M := G) (i := i) g) =
      GraphOfGroups.π₁Tree.of (𝔸 := starGraphOfGroups G) Set.univ
        (some i : (starSerreGraph I).V) g :=
  (starπ₁TreeEquivCoprodI G).symm_apply_eq.mpr (starπ₁TreeEquivCoprodI_of_some G i g).symm

/-- Canonical Bass–Serre `GTree` of `CoprodI G` transported from `starGraphOfGroups G` at `none`. -/
@[expose] noncomputable def bassSerreGTree : GTree.{max u w, max u w} (CoprodI G) :=
  let T₀ := SerreGraph.spanningTreeOfIsTree (starSerreGraph_isTree I)
  let b₀ : (starSerreGraph I).V := none
  ((starGraphOfGroups G).bassSerreGTree b₀).congrGroup
    ((T₀.π₁Equivπ₁Tree b₀ (starGraphOfGroups G)).trans (starπ₁TreeEquivCoprodI G))

/-- Every dart stabilizer of `Monoid.CoprodI.bassSerreGTree G` is trivial (`⊥`). -/
theorem stabilizer_bassSerreGTree_dart (e : (bassSerreGTree G).E) :
    MulAction.stabilizer (CoprodI G) e = ⊥ := by
  let T₀ := SerreGraph.spanningTreeOfIsTree (starSerreGraph_isTree I)
  let b₀ : (starSerreGraph I).V := none
  let φ := (T₀.π₁Equivπ₁Tree b₀ (starGraphOfGroups G)).trans (starπ₁TreeEquivCoprodI G)
  refine eq_bot_iff.mpr fun z hz ↦ Subgroup.mem_bot.mpr ?_
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp
    (GTree.stabilizer_congrGroup_dart ((starGraphOfGroups G).bassSerreGTree b₀) φ e ▸ hz)
  obtain ⟨_, p, c, rfl⟩ :=
    (starGraphOfGroups G).exists_edgeHom_of_mem_stabilizer_bassSerreGTree b₀ hγ
  have hc : c = 1 := @Subsingleton.elim PUnit.{1} inferInstance c 1
  rw [hc, map_one, map_one]

/-- Over an outer vertex `some i`, the stabilizer of `x` in `bassSerreGTree G` is a conjugate of
`(CoprodI.of (i := i)).range`. -/
theorem stabilizer_bassSerreGTree_vertex_of_mapV_eq_some {x : (bassSerreGTree G).V} {i : I}
    (hx : ((starGraphOfGroups G).bassSerrePathProj (none : (starSerreGraph I).V)).mapV x = some i) :
    ∃ g : CoprodI G, MulAction.stabilizer (CoprodI G) x =
      MulAut.conj g • (CoprodI.of (M := G) (i := i)).range := by
  let T₀ := SerreGraph.spanningTreeOfIsTree (starSerreGraph_isTree I)
  let b₀ : (starSerreGraph I).V := none; let vᵢ : (starSerreGraph I).V := some i
  let e₂ := starπ₁TreeEquivCoprodI G
  let φ := (T₀.π₁Equivπ₁Tree b₀ (starGraphOfGroups G)).trans e₂
  have hconv := GTree.stabilizer_congrGroup_vertex ((starGraphOfGroups G).bassSerreGTree b₀) φ x
  have hall : ∀ x₁ : ((starGraphOfGroups G).bassSerrePathGraph b₀).V,
      ((starGraphOfGroups G).bassSerrePathProj b₀).mapV x₁ = vᵢ → ∃ g : CoprodI G,
        (@MulAction.stabilizer (GraphOfGroups.π₁ (starGraphOfGroups G) b₀)
          ((starGraphOfGroups G).bassSerreGTree b₀).V _
          ((starGraphOfGroups G).bassSerreGTree b₀).instMulActionV x₁).map φ.toMonoidHom =
          MulAut.conj g • (CoprodI.of (M := G) (i := i)).range := fun x₁ hx₁ ↦ by
    induction x₁ using (starGraphOfGroups G).bassSerreVertex_induction_on b₀ with | @h v p =>
    rw [GraphOfGroups.bassSerreProj_mapV_mk] at hx₁; subst hx₁
    have hstab := (starGraphOfGroups G).stabilizer_bassSerreVertexMk b₀ p
    let c₀ : CoprodI G := e₂ (p.toπ₁Tree Set.univ)
    have hconj_of : ∀ u : G i, φ (GraphOfGroups.π₁.vertexHom p u) =
        c₀ * CoprodI.of (M := G) (i := i) u * c₀⁻¹ := fun u ↦ by
      have h1 : @Eq (GraphOfGroups.π₁Tree (starGraphOfGroups G) Set.univ)
          (T₀.π₁Equivπ₁Tree b₀ (starGraphOfGroups G) (GraphOfGroups.π₁.vertexHom p u))
          (p.toπ₁Tree Set.univ * GraphOfGroups.π₁Tree.of Set.univ vᵢ u *
            (p.toπ₁Tree Set.univ)⁻¹) := T₀.π₁Equivπ₁Tree_vertexHom b₀ (starGraphOfGroups G) p u
      exact (@congrArg (GraphOfGroups.π₁Tree (starGraphOfGroups G) Set.univ) (CoprodI G) _ _
        (e₂ : GraphOfGroups.π₁Tree (starGraphOfGroups G) Set.univ → CoprodI G) h1).trans (by
          rw [map_mul, map_mul, map_inv, starπ₁TreeEquivCoprodI_of_some])
    refine ⟨c₀, ?_⟩; ext z
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply,
      MonoidHom.mem_range]
    refine ⟨?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · rintro ⟨γ, hγ, rfl⟩
      obtain ⟨g, rfl⟩ : γ ∈ (GraphOfGroups.π₁.vertexHom p).range := hstab ▸
        ((starGraphOfGroups G).mem_stabilizer_bassSerreGTree_vertex_iff b₀ _ γ).mp hγ
      let g₀ : G i := g; exact ⟨g₀, by rw [hconj_of g₀]; group⟩
    · let g' : (starGraphOfGroups G).vertexGroup vᵢ := g
      exact ⟨GraphOfGroups.π₁.vertexHom p g',
        ((starGraphOfGroups G).mem_stabilizer_bassSerreGTree_vertex_iff b₀ _ _).mpr
          (hstab.symm ▸ ⟨g', rfl⟩), by rw [hconj_of g, hg]; group⟩
  obtain ⟨g, hg⟩ := hall x hx; exact ⟨g, hconv.trans hg⟩

/-- Over the central vertex `none`, the stabilizer of any vertex `x` of `bassSerreGTree G` is
`⊥`. -/
theorem stabilizer_bassSerreGTree_vertex_of_mapV_eq_none {x : (bassSerreGTree G).V}
    (hx : ((starGraphOfGroups G).bassSerrePathProj (none : (starSerreGraph I).V)).mapV x = none) :
    MulAction.stabilizer (CoprodI G) x = ⊥ := by
  let T₀ := SerreGraph.spanningTreeOfIsTree (starSerreGraph_isTree I)
  let b₀ : (starSerreGraph I).V := none
  let φ := (T₀.π₁Equivπ₁Tree b₀ (starGraphOfGroups G)).trans (starπ₁TreeEquivCoprodI G)
  refine eq_bot_iff.mpr fun z hz ↦ Subgroup.mem_bot.mpr ?_
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp
    (GTree.stabilizer_congrGroup_vertex ((starGraphOfGroups G).bassSerreGTree b₀) φ x ▸ hz)
  obtain ⟨v, p, u, hv, rfl⟩ :=
    (starGraphOfGroups G).exists_vertexHom_of_mem_stabilizer_bassSerreGTree b₀ hγ
  obtain rfl : v = b₀ := hv.symm.trans hx
  have hu : u = 1 := @Subsingleton.elim PUnit.{w + 1} inferInstance u 1
  rw [hu, map_one, map_one]

/-- Every vertex stabilizer of `Monoid.CoprodI.bassSerreGTree G` is either `⊥` (over `none`) or a
conjugate `MulAut.conj g • (CoprodI.of (i := i)).range` (over `some i`). -/
theorem stabilizer_bassSerreGTree_vertex_eq_bot_or_conj (x : (bassSerreGTree G).V) :
    MulAction.stabilizer (CoprodI G) x = ⊥ ∨ ∃ (i : I) (g : CoprodI G),
      MulAction.stabilizer (CoprodI G) x = MulAut.conj g • (CoprodI.of (M := G) (i := i)).range :=
  match h : ((starGraphOfGroups G).bassSerrePathProj (none : (starSerreGraph I).V)).mapV x with
  | none => .inl (stabilizer_bassSerreGTree_vertex_of_mapV_eq_none G h)
  | some i => let ⟨g, hg⟩ := stabilizer_bassSerreGTree_vertex_of_mapV_eq_some G h; .inr ⟨i, g, hg⟩

/-- **Kurosh's Subgroup Theorem for Indexed Free Products (`Monoid.CoprodI`)**: discarding central
vertex orbits yields an explicit isomorphism between `H ≤ CoprodI G` and the free product of its
outer-orbit stabilizers with `FreeGroup ↥(O_H \ T_H.darts)`. -/
noncomputable def kuroshSubgroupEquiv (H : Subgroup (CoprodI G))
    {T_H : ((bassSerreGTree G).toSerreGraph.quotientGraph H).SpanningTree}
    {O_H : Set ((bassSerreGTree G).toSerreGraph.quotientGraph H).E}
    (hO_H : ((bassSerreGTree G).toSerreGraph.quotientGraph H).IsOrientation O_H)
    (L : SerreGraph.QuotientLift (bassSerreGTree G).toSerreGraph H T_H) :
    H ≃* Monoid.Coprod
      (CoprodI fun s : {v : ((bassSerreGTree G).toSerreGraph.quotientGraph H).V //
          ((starGraphOfGroups G).bassSerrePathProj (none : (starSerreGraph I).V)).mapV (L.liftV v) ≠
            none} ↦ ↥(MulAction.stabilizer H (L.liftV s.1)))
      (FreeGroup ↥(O_H \ T_H.darts)) :=
  have hsub : ∀ v : ((bassSerreGTree G).toSerreGraph.quotientGraph H).V,
      ¬ (((starGraphOfGroups G).bassSerrePathProj (none : (starSerreGraph I).V)).mapV (L.liftV v) ≠
          none) → Subsingleton ↥(MulAction.stabilizer H (L.liftV v)) := fun v hv ↦
    ⟨fun a b ↦ Subtype.ext <| Subtype.ext <| by
      have hbot := stabilizer_bassSerreGTree_vertex_of_mapV_eq_none G (Classical.not_not.mp hv)
      have ha : a.1.1 ∈ MulAction.stabilizer (CoprodI G) (L.liftV v) := a.2
      have hb : b.1.1 ∈ MulAction.stabilizer (CoprodI G) (L.liftV v) := b.2
      rw [hbot, Subgroup.mem_bot] at ha hb; exact ha.trans hb.symm⟩
  ((bassSerreGTree G).kuroshSubgroupEquiv (stabilizer_bassSerreGTree_dart G) H hO_H L).trans
    (MulEquiv.coprodCongr (equivSubtypeOfSubsingleton _ _ hsub) (MulEquiv.refl _))

/-- **Kurosh Decomposition Theorem for `Monoid.CoprodI`**: every subgroup `H ≤ CoprodI G` is
isomorphic to `(CoprodI fun j : J ↦ K j) ∗ FreeGroup B` where each `(K j).map H.subtype` equals
`H ⊓ MulAut.conj g • (CoprodI.of (i := i)).range`. -/
theorem exists_kurosh_decomposition (H : Subgroup (CoprodI G)) :
    ∃ (J : Type (max u w)) (K : J → Subgroup H) (B : Type (max u w)),
      (∀ j : J, ∃ (i : I) (g : CoprodI G),
        (K j).map H.subtype = H ⊓ MulAut.conj g • (CoprodI.of (M := G) (i := i)).range) ∧
      Nonempty (H ≃* Monoid.Coprod (CoprodI fun j ↦ ↥(K j)) (FreeGroup B)) := by
  let T := bassSerreGTree G
  obtain ⟨T_H⟩ := (T.toSerreGraph.quotientGraph H).exists_spanningTree
    (T.toSerreGraph.quotientGraph_connected H T.isTree.connected)
  obtain ⟨L⟩ := SerreGraph.exists_quotientLift T.toSerreGraph H T_H
  obtain ⟨O_H, hO_H⟩ := SerreGraph.exists_isOrientation (T.toSerreGraph.quotientGraph H)
  let J := {v : (T.toSerreGraph.quotientGraph H).V //
    ((starGraphOfGroups G).bassSerrePathProj (none : (starSerreGraph I).V)).mapV (L.liftV v) ≠ none}
  refine ⟨J, fun s ↦ MulAction.stabilizer H (L.liftV s.1), ↥(O_H \ T_H.darts), fun s ↦ ?_,
    ⟨kuroshSubgroupEquiv G H hO_H L⟩⟩
  rw [T.map_stabilizer_subgroup_vertex H (L.liftV s.1)]
  cases hm : ((starGraphOfGroups G).bassSerrePathProj (none : (starSerreGraph I).V)).mapV
      (L.liftV s.1) with
  | none => exact (s.2 hm).elim
  | some i =>
    obtain ⟨g, hconj⟩ := stabilizer_bassSerreGTree_vertex_of_mapV_eq_some G hm
    exact ⟨i, g, by rw [hconj]⟩

end StarBassSerreTree

/-! ### Active `[Nontrivial]` witness for the free-kernel and Kurosh subgroup theorems -/

/-- Active non-vacuity witness: the folding homomorphism
`CoprodI (fun _ : Bool ↦ Multiplicative ℤ) →* Multiplicative ℤ` has a `[Nontrivial]` free kernel
admitting a Kurosh free-product decomposition. -/
theorem exists_nontrivial_free_ker_folding :
    ∃ K : Subgroup (CoprodI fun _ : Bool ↦ Multiplicative ℤ),
      Nontrivial K ∧ IsFreeGroup K ∧
        ∃ (J : Type) (F : J → Subgroup K) (B : Type),
          Nonempty (K ≃* Monoid.Coprod (CoprodI fun j ↦ ↥(F j)) (FreeGroup B)) := by
  let fam : Bool → Type := fun _ ↦ Multiplicative ℤ
  let fold : CoprodI fam →* Multiplicative ℤ := CoprodI.lift fun _ ↦ MonoidHom.id _
  let proj : CoprodI fam →* Multiplicative ℤ := CoprodI.lift fun b ↦ if b then MonoidHom.id _ else 1
  let w : CoprodI fam :=
    CoprodI.of (M := fam) (i := true) (Multiplicative.ofAdd (1 : ℤ)) *
      (CoprodI.of (M := fam) (i := false) (Multiplicative.ofAdd (1 : ℤ)))⁻¹
  have hw_ker : w ∈ fold.ker := by simp [fold, w]
  have hw_ne : (⟨w, hw_ker⟩ : fold.ker) ≠ 1 := fun h ↦ by
    have hw1 : w = 1 := congrArg Subtype.val h
    have hp : proj w = 1 := by rw [hw1, map_one]
    simp only [proj, w, map_mul, map_inv, CoprodI.lift_of, ↓reduceIte, Bool.false_eq_true,
      MonoidHom.id_apply, MonoidHom.one_apply, inv_one, mul_one] at hp
    exact one_ne_zero (Multiplicative.toAdd.congr_arg hp : (1 : ℤ) = 0)
  let T₀ : (starSerreGraph Bool).SpanningTree :=
    SerreGraph.spanningTreeOfIsTree (starSerreGraph_isTree Bool)
  let e := starπ₁TreeEquivCoprodI fam
  have hFreePre : IsFreeGroup (fold.comp e.toMonoidHom).ker :=
    GraphOfGroups.π₁Tree.isFreeGroup_ker_of_injective_of T₀ (starGraphOfGroups fam)
      (fold.comp e.toMonoidHom) fun
      | none => fun x y _ ↦ @Subsingleton.elim PUnit.{1} inferInstance x y
      | some b => fun (x y : fam b) hxy ↦ by
          have hx : fold (e (GraphOfGroups.π₁Tree.of (𝔸 := starGraphOfGroups fam)
              Set.univ (some b : (starSerreGraph Bool).V) x)) = x :=
            (congrArg fold (starπ₁TreeEquivCoprodI_of_some fam b x)).trans
              (CoprodI.lift_of _ x)
          have hy : fold (e (GraphOfGroups.π₁Tree.of (𝔸 := starGraphOfGroups fam)
              Set.univ (some b : (starSerreGraph Bool).V) y)) = y :=
            (congrArg fold (starπ₁TreeEquivCoprodI_of_some fam b y)).trans
              (CoprodI.lift_of _ y)
          exact hx.symm.trans ((hxy : fold (e _) = fold (e _)).trans hy)
  let isoKer : (fold.comp e.toMonoidHom).ker ≃* fold.ker :=
    { toFun := fun z ↦ ⟨e z.1, z.2⟩
      invFun := fun k ↦ ⟨e.symm k.1, by
        change fold (e (e.symm k.1)) = 1
        rw [e.apply_symm_apply]
        exact k.2⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun k ↦ Subtype.ext (e.apply_symm_apply k.1)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (map_mul e z₁.1 z₂.1) }
  obtain ⟨J, F, B, -, hIso⟩ := exists_kurosh_decomposition fam fold.ker
  exact ⟨fold.ker, ⟨⟨⟨w, hw_ker⟩, 1, hw_ne⟩⟩,
    ((@IsFreeGroup.basis _ _ hFreePre).map isoKer).isFreeGroup, J, F, B, hIso⟩

end Monoid.CoprodI
end
