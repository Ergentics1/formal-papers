module

public import PaperLib.GroupTheory.BassSerre.SubgroupTheorem
public import PaperLib.GroupTheory.Geometric.CylinderTree.Acylindricity
public import PaperLib.GroupTheory.Geometric.CylinderTree.Basic
public import PaperLib.GroupTheory.Geometric.CylinderTree.Tree
public import TauCeti.GroupTheory.GraphOfGroups.OneEdge

import PaperLib.GroupTheory.GraphOfGroups.FundamentalGroupoid

/-!
# Segment Actions on Serre Trees and Amalgamated Free Products

This module establishes the segment-action half of the one-edge Bass–Serre splitting dictionary,
relating geometric-edge-transitive actions on Serre trees without inversions to amalgamated free
products (`Monoid.PushoutI`), along with the dichotomy between segment and loop actions:
1. Pullback `TauCeti.GTree.comap` along `φ : G →* H` and isomorphism transport `congrEquiv`.
2. Exclusive dichotomy between `TauCeti.GTree.IsSegmentAction` (`Nat.card V(G \ T) = 2`) and
   `TauCeti.GTree.IsLoopAction` (`Nat.card V(G \ T) = 1`) for geometric-edge-transitive `G`-trees.
3. Segment Bass–Serre tree `Monoid.PushoutI.bassSerreGTree` of `A ∗_C B`, its global fixed-point
   criterion (`f.range = ⊤ ∨ g.range = ⊤`), and converse splitting `IsSegmentAction.pushoutIEquiv`.

## Main declarations

* `TauCeti.GTree.comap`, `TauCeti.GTree.congrEquiv`, `TauCeti.GTree.quotientVertexCongrEquiv`
* `TauCeti.GTree.IsSegmentAction`, `TauCeti.GTree.IsLoopAction`,
  `TauCeti.GTree.not_isSegmentAction_and_isLoopAction`,
  `TauCeti.GTree.isSegmentAction_or_isLoopAction`, `TauCeti.GTree.quotientDartEquivBool`,
  `TauCeti.GTree.IsSegmentAction.quotientVertexEquivBool`,
  `TauCeti.GTree.IsSegmentAction.card_quotientVertex`,
  `TauCeti.GTree.IsLoopAction.card_quotientVertex`, `TauCeti.GTree.IsSegmentAction.pushoutIEquiv`
* `Monoid.PushoutI.bassSerreGTree`, `Monoid.PushoutI.bassSerreBaseDart`,
  `Monoid.PushoutI.bassSerreLeftVertex`, `Monoid.PushoutI.bassSerreRightVertex`,
  `Monoid.PushoutI.instIsSegmentActionBassSerreGTree`,
  `Monoid.PushoutI.isEllipticSubgroup_top_bassSerreGTree_iff`,
  `Monoid.PushoutI.not_isEllipticSubgroup_top_bassSerreGTree_of_ne_top`,
  `TauCeti.GTree.isLoopAction_and_not_isSegmentAction_line`,
  `TauCeti.GTree.exists_nontrivial_isSegmentAction_and_not_isLoopAction`
-/

public section
universe u v w w' x
namespace TauCeti.GTree

/-! ### Pullback along group homomorphisms -/
section Comap
variable {G : Type w} {H : Type w'} {K : Type x} [Group G] [Group H] [Group K]
/-- Pull back a `GTree.{u, v} H` along a group homomorphism `φ : G →* H`. -/
@[expose] def comap (T : GTree.{u, v} H) (φ : G →* H) : GTree.{u, v} G :=
  ⟨T.toSerreGraph, T.isTree, T.action.comp φ, fun g e ↦ T.action_smul_ne_rev (φ g) e⟩

/-- Definitional unfolding of `TauCeti.GTree.comap`. -/
theorem comap_def (T : GTree.{u, v} H) (φ : G →* H) : T.comap φ =
    ⟨T.toSerreGraph, T.isTree, T.action.comp φ, fun g e ↦ T.action_smul_ne_rev (φ g) e⟩ := (rfl)

/-- The underlying Serre graph of `T.comap φ` is `T.toSerreGraph`. -/
@[simp, grind =] theorem comap_toSerreGraph (T : GTree.{u, v} H) (φ : G →* H) :
    (T.comap φ).toSerreGraph = T.toSerreGraph := (rfl)

/-- The action homomorphism of `T.comap φ` is `T.action.comp φ`. -/
@[simp, grind =] theorem comap_action (T : GTree.{u, v} H) (φ : G →* H) :
    (T.comap φ).action = T.action.comp φ := (rfl)

/-- Cast `v : T.V` to `(T.comap φ).V`. -/
@[expose, reducible] def toComapV (T : GTree.{u, v} H) (φ : G →* H) (v : T.V) : (T.comap φ).V := v

/-- Cast `v : (T.comap φ).V` back to `T.V`. -/
@[expose, reducible] def ofComapV (T : GTree.{u, v} H) (φ : G →* H) (v : (T.comap φ).V) : T.V := v

/-- Cast `e : T.E` to `(T.comap φ).E`. -/
@[expose, reducible] def toComapE (T : GTree.{u, v} H) (φ : G →* H) (e : T.E) : (T.comap φ).E := e

/-- Cast `e : (T.comap φ).E` back to `T.E`. -/
@[expose, reducible] def ofComapE (T : GTree.{u, v} H) (φ : G →* H) (e : (T.comap φ).E) : T.E := e

/-- Cast `y : T.GeomEdge` to `(T.comap φ).GeomEdge`. -/
@[expose, reducible] def toComapGeomEdge (T : GTree.{u, v} H) (φ : G →* H) (y : T.GeomEdge) :
    (T.comap φ).GeomEdge := y

/-- Cast `y : (T.comap φ).GeomEdge` back to `T.GeomEdge`. -/
@[expose, reducible] def ofComapGeomEdge (T : GTree.{u, v} H) (φ : G →* H)
    (y : (T.comap φ).GeomEdge) : T.GeomEdge := y

/-- Action of `g : G` on a vertex of `T.comap φ` acts via `φ g` on `T.V`. -/
@[simp, grind =] theorem comap_smul_vertex (T : GTree.{u, v} H) (φ : G →* H) (g : G)
    (v : (T.comap φ).V) : g • v = T.toComapV φ (φ g • T.ofComapV φ v) := (rfl)

/-- Action of `g : G` on a dart of `T.comap φ` acts via `φ g` on `T.E`. -/
@[simp, grind =] theorem comap_smul_dart (T : GTree.{u, v} H) (φ : G →* H) (g : G)
    (e : (T.comap φ).E) : g • e = T.toComapE φ (φ g • T.ofComapE φ e) := (rfl)

/-- Action of `g : G` on a geometric edge of `T.comap φ` acts via `φ g` on `T.GeomEdge`. -/
@[simp, grind =] theorem comap_smul_geomEdge (T : GTree.{u, v} H) (φ : G →* H) (g : G)
    (y : (T.comap φ).GeomEdge) :
    g • y = T.toComapGeomEdge φ (φ g • T.ofComapGeomEdge φ y) := by
  obtain ⟨e, rfl⟩ := T.toGeomEdge_surjective (T.ofComapGeomEdge φ y)
  change g • (T.comap φ).toGeomEdge (T.toComapE φ e) = T.toComapGeomEdge φ (φ g • T.toGeomEdge e)
  rw [smul_toGeomEdge_def, smul_toGeomEdge_def]; rfl

/-- Vertex stabilizers in `T.comap φ` are preimages under `φ` of vertex stabilizers in `T`. -/
@[simp, grind =] theorem stabilizer_comap (T : GTree.{u, v} H) (φ : G →* H) (v : (T.comap φ).V) :
    MulAction.stabilizer G v = (MulAction.stabilizer H (T.ofComapV φ v)).comap φ := by ext; rfl

/-- Dart stabilizers in `T.comap φ` are preimages under `φ` of dart stabilizers in `T`. -/
@[simp, grind =] theorem stabilizer_comap_dart (T : GTree.{u, v} H) (φ : G →* H)
    (e : (T.comap φ).E) :
    MulAction.stabilizer G e = (MulAction.stabilizer H (T.ofComapE φ e)).comap φ := by ext; rfl

/-- Geometric-edge stabilizers in `T.comap φ` are preimages under `φ` of those in `T`. -/
@[simp, grind =] theorem stabilizer_comap_geomEdge (T : GTree.{u, v} H) (φ : G →* H)
    (y : (T.comap φ).GeomEdge) :
    MulAction.stabilizer G y = (MulAction.stabilizer H (T.ofComapGeomEdge φ y)).comap φ := by
  obtain ⟨e, rfl⟩ := (T.comap φ).toGeomEdge_surjective y
  rw [stabilizer_toGeomEdge, stabilizer_comap_dart]
  exact congrArg (Subgroup.comap φ) (stabilizer_toGeomEdge (T := T) e).symm

/-- An element `g : G` is elliptic on `T.comap φ` iff `φ g` is elliptic on `T`. -/
@[simp, grind =] theorem isElliptic_comap_iff (T : GTree.{u, v} H) (φ : G →* H) (g : G) :
    (T.comap φ).IsElliptic g ↔ T.IsElliptic (φ g) := by rw [isElliptic_iff, isElliptic_iff]; rfl

/-- An element `g : G` is hyperbolic on `T.comap φ` iff `φ g` is hyperbolic on `T`. -/
@[simp, grind =] theorem isHyperbolic_comap_iff (T : GTree.{u, v} H) (φ : G →* H) (g : G) :
    (T.comap φ).IsHyperbolic g ↔ T.IsHyperbolic (φ g) := by
  rw [isHyperbolic_iff, isHyperbolic_iff]; rfl

/-- The translation length of `g : G` on `T.comap φ` equals that of `φ g` on `T`. -/
@[simp, grind =] theorem translationLength_comap (T : GTree.{u, v} H) (φ : G →* H) (g : G) :
    (T.comap φ).translationLength g = T.translationLength (φ g) := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := exists_dist_eq_translationLength (T := T) (φ g)
    exact (translationLength_le (T := T.comap φ) g (T.toComapV φ v)).trans hv.le
  · obtain ⟨v, hv⟩ := exists_dist_eq_translationLength (T := T.comap φ) g
    exact (translationLength_le (T := T) (φ g) (T.ofComapV φ v)).trans hv.le

/-- A subgroup `S ≤ G` is elliptic on `T.comap φ` iff its image `S.map φ` is elliptic on `T`. -/
@[simp, grind =] theorem isEllipticSubgroup_comap_iff (T : GTree.{u, v} H) (φ : G →* H)
    (S : Subgroup G) :
    (T.comap φ).IsEllipticSubgroup S ↔ T.IsEllipticSubgroup (S.map φ) := by
  simp only [isEllipticSubgroup_iff, stabilizer_comap, Subgroup.map_le_iff_le_comap]; rfl

/-- Pulling back `T` along the identity homomorphism `MonoidHom.id G` returns `T`. -/
@[simp, grind =] theorem comap_id (T : GTree.{u, v} G) : T.comap (MonoidHom.id G) = T := by
  cases T; rfl

/-- Pullback of `G`-trees is contravariantly functorial under composition of homomorphisms. -/
@[simp, grind =] theorem comap_comp (T : GTree.{u, v} K) (ψ : H →* K) (φ : G →* H) :
    T.comap (ψ.comp φ) = (T.comap ψ).comap φ := by cases T; rfl

/-- Transport `G`-trees covariantly across a group isomorphism `e : G ≃* H`. -/
@[expose] def congrEquiv (e : G ≃* H) : GTree.{u, v} G ≃ GTree.{u, v} H where
  toFun T := T.comap e.symm.toMonoidHom
  invFun T := T.comap e.toMonoidHom
  left_inv T := (comap_comp T e.symm.toMonoidHom e.toMonoidHom).symm.trans <| by
    rw [show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G by ext; simp, comap_id]
  right_inv T := (comap_comp T e.toMonoidHom e.symm.toMonoidHom).symm.trans <| by
    rw [show e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H by ext; simp, comap_id]

/-- Evaluation formula for `TauCeti.GTree.congrEquiv`. -/
theorem congrEquiv_apply (e : G ≃* H) (T : GTree.{u, v} G) :
    congrEquiv e T = T.comap e.symm.toMonoidHom := (rfl)

/-- The inverse of `congrEquiv e` is `congrEquiv e.symm`. -/
@[simp, grind =] theorem congrEquiv_symm (e : G ≃* H) :
    (congrEquiv.{u, v} e).symm = congrEquiv e.symm := (rfl)

/-- Transporting along `MulEquiv.refl G` is the identity equivalence on `GTree.{u, v} G`. -/
@[simp, grind =] theorem congrEquiv_refl :
    congrEquiv.{u, v} (MulEquiv.refl G) = Equiv.refl (GTree.{u, v} G) := by ext T; exact comap_id T

/-- `TauCeti.GTree.congrEquiv` respects composition of group isomorphisms. -/
theorem congrEquiv_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    (congrEquiv.{u, v} e₁).trans (congrEquiv e₂) = congrEquiv (e₁.trans e₂) := by
  ext T; exact (comap_comp T e₁.symm.toMonoidHom e₂.symm.toMonoidHom).symm

/-- Global fixed-point existence is invariant under `congrEquiv e`. -/
@[simp, grind =] theorem isEllipticSubgroup_top_congrEquiv_iff (e : G ≃* H) (T : GTree.{u, v} G) :
    (congrEquiv e T).IsEllipticSubgroup ⊤ ↔ T.IsEllipticSubgroup ⊤ := by
  rw [congrEquiv_apply, isEllipticSubgroup_comap_iff,
    show (⊤ : Subgroup H).map e.symm.toMonoidHom = ⊤ from
      eq_top_iff.mpr fun g _ ↦ ⟨e g, Subgroup.mem_top _, by simp⟩]

/-- Vertex stabilizers in `congrEquiv e T` are images under `e` of vertex stabilizers in `T`. -/
@[simp, grind =] theorem stabilizer_congrEquiv (e : G ≃* H) (T : GTree.{u, v} G)
    (v : (congrEquiv e T).V) :
    MulAction.stabilizer H v =
      (MulAction.stabilizer G (T.ofComapV e.symm.toMonoidHom v)).map e.toMonoidHom :=
  (stabilizer_comap T e.symm.toMonoidHom (v : (T.comap e.symm.toMonoidHom).V)).trans <| by
    ext h; simp only [Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun hh ↦ ⟨e.symm h, hh, e.apply_symm_apply h⟩, fun ⟨g, hg, hge⟩ ↦ by subst hge; simpa⟩

/-- Canonical bijection between quotient vertex sets induced by `congrEquiv e T`. -/
@[expose] def quotientVertexCongrEquiv (e : G ≃* H) (T : GTree.{u, v} G) :
    (T.toSerreGraph.quotientGraph G).V ≃ ((congrEquiv e T).toSerreGraph.quotientGraph H).V where
  toFun := Quotient.map' (T.toComapV e.symm.toMonoidHom) fun x₁ x₂ ⟨g, hg⟩ ↦ ⟨e g, by
    change T.toComapV e.symm.toMonoidHom (e.symm (e g) • x₂) = T.toComapV e.symm.toMonoidHom x₁
    rw [e.symm_apply_apply]; exact congrArg (T.toComapV e.symm.toMonoidHom) hg⟩
  invFun := Quotient.map' (T.ofComapV e.symm.toMonoidHom) fun _ _ ⟨h, hh⟩ ↦ ⟨e.symm h, hh⟩
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl

/-- Evaluation of `quotientVertexCongrEquiv e T` on a vertex orbit. -/
@[simp, grind =] theorem quotientVertexCongrEquiv_mapV (e : G ≃* H) (T : GTree.{u, v} G)
    (v : T.V) :
    quotientVertexCongrEquiv e T ((T.toSerreGraph.quotientHom G).mapV v) =
      (((congrEquiv e T).toSerreGraph).quotientHom H).mapV (T.toComapV e.symm.toMonoidHom v) := by
  rw [T.toSerreGraph.quotientHom_mapV_def G v,
    ((congrEquiv e T).toSerreGraph).quotientHom_mapV_def H (T.toComapV e.symm.toMonoidHom v)]
  rfl

/-- Evaluation of `(quotientVertexCongrEquiv e T).symm` on a vertex orbit. -/
@[simp, grind =] theorem quotientVertexCongrEquiv_symm_mapV (e : G ≃* H) (T : GTree.{u, v} G)
    (v : (congrEquiv e T).V) :
    (quotientVertexCongrEquiv e T).symm ((((congrEquiv e T).toSerreGraph).quotientHom H).mapV v) =
      (T.toSerreGraph.quotientHom G).mapV (T.ofComapV e.symm.toMonoidHom v) :=
  (quotientVertexCongrEquiv e T).symm_apply_eq.mpr (quotientVertexCongrEquiv_mapV e T v).symm
end Comap

/-! ### Segment actions, loop actions, and the edge-transitive dichotomy -/
section Dichotomy
variable {G : Type w} [Group G]
/-- Under a transitive action of `G` on `T.GeomEdge`, every dart lies in `G • e₀` or
`G • T.rev e₀`. -/
theorem exists_smul_dart_or_rev_of_pretransitive {T : GTree.{u, v} G}
    [MulAction.IsPretransitive G T.GeomEdge] (e₀ e : T.E) :
    (∃ g : G, g • e₀ = e) ∨ ∃ g : G, g • T.rev e₀ = e := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (T.toGeomEdge e₀) (T.toGeomEdge e)
  rw [smul_toGeomEdge_def, T.toGeomEdge_eq_toGeomEdge_iff] at hg
  exact hg.elim (fun h ↦ .inl ⟨g, h.symm⟩) fun h ↦ .inr ⟨g, by rw [← T.rev_smul, ← h]⟩

/-- Under a transitive action of `G` on `T.GeomEdge`, every vertex lies in `G • T.src e₀` or
`G • T.tgt e₀`. -/
theorem exists_smul_src_or_tgt_of_pretransitive {T : GTree.{u, v} G}
    [MulAction.IsPretransitive G T.GeomEdge] (e₀ : T.E) (v : T.V) :
    (∃ g : G, g • T.src e₀ = v) ∨ ∃ g : G, g • T.tgt e₀ = v := by
  obtain ⟨p⟩ := T.nonempty_path v (T.src e₀)
  rcases eq_or_ne p.length 0 with h0 | hpos
  · exact Quiver.Path.eq_of_length_zero p h0 ▸ .inl ⟨1, one_smul G _⟩
  · obtain ⟨_, f, _, -, -⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp p).mp hpos
    rcases exists_smul_dart_or_rev_of_pretransitive e₀ f.1 with ⟨g, hg⟩ | ⟨g, hg⟩
    · exact .inl ⟨g, by rw [← T.src_smul, hg, f.2.1]⟩
    · exact .inr ⟨g, by rw [← T.src_rev e₀, ← T.src_smul, hg, f.2.1]⟩

/-- A `G`-tree `T` is a *segment action* if `T.E` is nonempty, `G` acts transitively on
`T.GeomEdge`, and no element of `G` maps the source of a dart to its target. -/
class IsSegmentAction (T : GTree.{u, v} G) : Prop where
  /-- The tree has at least one dart. -/
  nonempty_dart : Nonempty T.E
  /-- `G` acts transitively on `T.GeomEdge`. -/
  pretransitive_geomEdge : MulAction.IsPretransitive G T.GeomEdge
  /-- No group element maps the source of any dart to its target. -/
  smul_src_ne_tgt : ∀ (g : G) (e : T.E), g • T.src e ≠ T.tgt e
attribute [instance] IsSegmentAction.nonempty_dart IsSegmentAction.pretransitive_geomEdge
/-- Unfolding characterization of `TauCeti.GTree.IsSegmentAction`. -/
@[grind =] theorem isSegmentAction_iff (T : GTree.{u, v} G) :
    T.IsSegmentAction ↔ Nonempty T.E ∧ MulAction.IsPretransitive G T.GeomEdge ∧
      ∀ (g : G) (e : T.E), g • T.src e ≠ T.tgt e :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A `G`-tree `T` is a *loop action* if `T.E` is nonempty and `G` acts transitively on both
`T.GeomEdge` and `T.V`. -/
class IsLoopAction (T : GTree.{u, v} G) : Prop where
  /-- The tree has at least one dart. -/
  nonempty_dart : Nonempty T.E
  /-- `G` acts transitively on `T.GeomEdge`. -/
  pretransitive_geomEdge : MulAction.IsPretransitive G T.GeomEdge
  /-- `G` acts transitively on `T.V`. -/
  pretransitive_vertex : MulAction.IsPretransitive G T.V
attribute [instance] IsLoopAction.nonempty_dart IsLoopAction.pretransitive_geomEdge
  IsLoopAction.pretransitive_vertex
/-- Unfolding characterization of `TauCeti.GTree.IsLoopAction`. -/
@[grind =] theorem isLoopAction_iff (T : GTree.{u, v} G) :
    T.IsLoopAction ↔
      Nonempty T.E ∧ MulAction.IsPretransitive G T.GeomEdge ∧ MulAction.IsPretransitive G T.V :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Segment actions and loop actions are mutually exclusive. -/
theorem not_isSegmentAction_and_isLoopAction (T : GTree.{u, v} G) :
    ¬ (T.IsSegmentAction ∧ T.IsLoopAction) := fun ⟨hseg, hloop⟩ ↦
  let ⟨e₀⟩ := hseg.nonempty_dart
  let ⟨g, hg⟩ := @MulAction.exists_smul_eq G T.V _ hloop.pretransitive_vertex (T.src e₀) (T.tgt e₀)
  hseg.smul_src_ne_tgt g e₀ hg

/-- **Dichotomy of Geometric-Edge-Transitive `G`-Trees**: any `G`-tree with nonempty dart set and
transitive `G`-action on `T.GeomEdge` is either a segment action or a loop action. -/
theorem isSegmentAction_or_isLoopAction (T : GTree.{u, v} G) [hE : Nonempty T.E]
    [hGeom : MulAction.IsPretransitive G T.GeomEdge] : T.IsSegmentAction ∨ T.IsLoopAction := by
  by_cases h : ∀ (g : G) (e : T.E), g • T.src e ≠ T.tgt e
  · exact .inl ⟨hE, hGeom, h⟩
  · push Not at h; obtain ⟨g₀, e₀, hg₀⟩ := h
    have horb : ∀ z : T.V, ∃ a : G, a • T.src e₀ = z := fun z ↦
      (exists_smul_src_or_tgt_of_pretransitive e₀ z).elim id
        fun ⟨a, ha⟩ ↦ ⟨a * g₀, by rw [mul_smul, hg₀, ha]⟩
    refine .inr ⟨hE, hGeom, ⟨fun x y ↦ ?_⟩⟩
    obtain ⟨a, rfl⟩ := horb x; obtain ⟨b, rfl⟩ := horb y
    exact ⟨b * a⁻¹, by rw [mul_smul, inv_smul_smul]⟩

private theorem pretransitive_geomEdge_congrEquiv_iff {H : Type w'} [Group H] (e : G ≃* H)
    (T : GTree.{u, v} G) :
    MulAction.IsPretransitive H (congrEquiv e T).GeomEdge ↔
      MulAction.IsPretransitive G T.GeomEdge := by
  refine ⟨fun hGeom ↦ ⟨fun x y ↦ ?_⟩, fun hGeom ↦ ⟨fun x y ↦ ?_⟩⟩
  · obtain ⟨h, hh⟩ := @MulAction.exists_smul_eq H (congrEquiv e T).GeomEdge _ hGeom
      (T.toComapGeomEdge e.symm.toMonoidHom x) (T.toComapGeomEdge e.symm.toMonoidHom y)
    exact ⟨e.symm h, (comap_smul_geomEdge T e.symm.toMonoidHom h _).symm.trans hh⟩
  · obtain ⟨g, hg⟩ := @MulAction.exists_smul_eq G T.GeomEdge _ hGeom
      (T.ofComapGeomEdge e.symm.toMonoidHom x) (T.ofComapGeomEdge e.symm.toMonoidHom y)
    refine ⟨e g, (comap_smul_geomEdge T e.symm.toMonoidHom (e g) _).trans ?_⟩
    rw [show e.symm.toMonoidHom (e g) = g from e.symm_apply_apply g]; exact hg

/-- Being a segment action is invariant under `congrEquiv e`. -/
@[simp, grind =] theorem isSegmentAction_congrEquiv_iff {H : Type w'} [Group H] (e : G ≃* H)
    (T : GTree.{u, v} G) : (congrEquiv e T).IsSegmentAction ↔ T.IsSegmentAction := by
  rw [isSegmentAction_iff, isSegmentAction_iff, pretransitive_geomEdge_congrEquiv_iff]
  refine ⟨fun ⟨hE, hGeom, hne⟩ ↦ ⟨hE, hGeom, fun g d hd ↦ hne (e g) d ?_⟩,
    fun ⟨hE, hGeom, hne⟩ ↦ ⟨hE, hGeom, fun h d hd ↦ hne (e.symm h) d hd⟩⟩
  change T.toComapV e.symm.toMonoidHom (e.symm (e g) • T.src d) = T.tgt d; rwa [e.symm_apply_apply]

/-- Being a loop action is invariant under `congrEquiv e`. -/
@[simp, grind =] theorem isLoopAction_congrEquiv_iff {H : Type w'} [Group H] (e : G ≃* H)
    (T : GTree.{u, v} G) : (congrEquiv e T).IsLoopAction ↔ T.IsLoopAction := by
  rw [isLoopAction_iff, isLoopAction_iff, pretransitive_geomEdge_congrEquiv_iff]
  refine ⟨fun ⟨hE, hGeom, hV⟩ ↦ ⟨hE, hGeom, ⟨fun x y ↦ ?_⟩⟩,
    fun ⟨hE, hGeom, hV⟩ ↦ ⟨hE, hGeom, ⟨fun x y ↦ ?_⟩⟩⟩
  · obtain ⟨h, hh⟩ := @MulAction.exists_smul_eq H (congrEquiv e T).V _ hV
      (T.toComapV e.symm.toMonoidHom x) (T.toComapV e.symm.toMonoidHom y)
    exact ⟨e.symm h, hh⟩
  · obtain ⟨g, hg⟩ := @MulAction.exists_smul_eq G T.V _ hV
      (T.ofComapV e.symm.toMonoidHom x) (T.ofComapV e.symm.toMonoidHom y)
    exact ⟨e g, by
      change T.toComapV e.symm.toMonoidHom (e.symm (e g) • _) = y; rwa [e.symm_apply_apply]⟩

/-- Under a geometric-edge-transitive `G`-action, a dart `e₀` identifies
`(T.toSerreGraph.quotientGraph G).E` with `Bool` (`[e₀] ↦ false`, `[T.rev e₀] ↦ true`). -/
noncomputable def quotientDartEquivBool {T : GTree.{u, v} G}
    [MulAction.IsPretransitive G T.GeomEdge] (e₀ : T.E) :
    (T.toSerreGraph.quotientGraph G).E ≃ Bool :=
  (Equiv.ofBijective (fun b : Bool ↦ (T.toSerreGraph.quotientHom G).mapE (cond b (T.rev e₀) e₀))
    ⟨fun b₁ b₂ h ↦ by
      have hne : (T.toSerreGraph.quotientHom G).mapE e₀ ≠
          (T.toSerreGraph.quotientHom G).mapE (T.rev e₀) := fun heq ↦
        let ⟨g, hg⟩ := (T.toSerreGraph.quotientHom_mapE_eq_iff G).mp heq; T.smul_ne_rev g e₀ hg
      cases b₁ <;> cases b₂ <;> [rfl; exact absurd h hne; exact absurd h.symm hne; rfl],
     fun d ↦ by
      obtain ⟨e, rfl⟩ := T.toSerreGraph.quotientHom_mapE_surjective G d
      rcases exists_smul_dart_or_rev_of_pretransitive e₀ e with ⟨g, rfl⟩ | ⟨g, rfl⟩
      · exact ⟨false, (T.toSerreGraph.quotientHom_mapE_smul G g e₀).symm⟩
      · exact ⟨true, (T.toSerreGraph.quotientHom_mapE_smul G g (T.rev e₀)).symm⟩⟩).symm

/-- Evaluation formula for `(quotientDartEquivBool e₀).symm`. -/
@[simp, grind =] theorem quotientDartEquivBool_symm_apply {T : GTree.{u, v} G}
    [MulAction.IsPretransitive G T.GeomEdge] (e₀ : T.E) (b : Bool) :
    (quotientDartEquivBool e₀).symm b =
      (T.toSerreGraph.quotientHom G).mapE (cond b (T.rev e₀) e₀) := (rfl)

/-- `quotientDartEquivBool e₀` maps the quotient orbit of `e₀` to `false`. -/
@[simp, grind =] theorem quotientDartEquivBool_mapE_self {T : GTree.{u, v} G}
    [MulAction.IsPretransitive G T.GeomEdge] (e₀ : T.E) :
    quotientDartEquivBool e₀ ((T.toSerreGraph.quotientHom G).mapE e₀) = false :=
  (quotientDartEquivBool e₀).apply_symm_apply false

/-- `quotientDartEquivBool e₀` maps the quotient orbit of `T.rev e₀` to `true`. -/
@[grind =] theorem quotientDartEquivBool_mapE_rev {T : GTree.{u, v} G}
    [MulAction.IsPretransitive G T.GeomEdge] (e₀ : T.E) :
    quotientDartEquivBool e₀ ((T.toSerreGraph.quotientHom G).mapE (T.rev e₀)) = true :=
  (quotientDartEquivBool e₀).apply_symm_apply true

/-- `quotientDartEquivBool e₀` intertwines dart reversal on `G \ T` with Boolean negation. -/
@[simp, grind =] theorem quotientDartEquivBool_rev {T : GTree.{u, v} G}
    [MulAction.IsPretransitive G T.GeomEdge] (e₀ : T.E) (d : (T.toSerreGraph.quotientGraph G).E) :
    quotientDartEquivBool e₀ ((T.toSerreGraph.quotientGraph G).rev d) =
      !(quotientDartEquivBool e₀ d) := by
  obtain ⟨b, rfl⟩ := (quotientDartEquivBool e₀).symm.surjective d
  rw [(quotientDartEquivBool e₀).apply_symm_apply]
  cases b <;> [rw [quotientDartEquivBool_symm_apply, Bool.cond_false, ← SerreGraph.Hom.map_rev,
    quotientDartEquivBool_mapE_rev];
    rw [quotientDartEquivBool_symm_apply, Bool.cond_true, ← SerreGraph.Hom.map_rev, T.rev_rev,
      quotientDartEquivBool_mapE_self]] <;> rfl

/-- For a segment `G`-tree `T` and dart `e₀ : T.E`, `(T.toSerreGraph.quotientGraph G).V` is in
canonical bijection with `Bool` (`[T.src e₀] ↦ false`, `[T.tgt e₀] ↦ true`). -/
noncomputable def IsSegmentAction.quotientVertexEquivBool {T : GTree.{u, v} G}
    [T.IsSegmentAction] (e₀ : T.E) : (T.toSerreGraph.quotientGraph G).V ≃ Bool :=
  (Equiv.ofBijective
    (fun b : Bool ↦ (T.toSerreGraph.quotientHom G).mapV (cond b (T.tgt e₀) (T.src e₀)))
    ⟨fun b₁ b₂ h ↦ by
      have hne : (T.toSerreGraph.quotientHom G).mapV (T.src e₀) ≠
          (T.toSerreGraph.quotientHom G).mapV (T.tgt e₀) := fun heq ↦
        let ⟨g, hg⟩ := (T.toSerreGraph.quotientHom_mapV_eq_iff G).mp heq
        IsSegmentAction.smul_src_ne_tgt g e₀ hg
      cases b₁ <;> cases b₂ <;> [rfl; exact absurd h hne; exact absurd h.symm hne; rfl],
     fun q ↦ by
      obtain ⟨v, rfl⟩ := T.toSerreGraph.quotientHom_mapV_surjective G q
      rcases exists_smul_src_or_tgt_of_pretransitive e₀ v with ⟨g, rfl⟩ | ⟨g, rfl⟩
      · exact ⟨false, (T.toSerreGraph.quotientHom_mapV_smul G g (T.src e₀)).symm⟩
      · exact ⟨true, (T.toSerreGraph.quotientHom_mapV_smul G g (T.tgt e₀)).symm⟩⟩).symm

/-- Evaluation formula for `(IsSegmentAction.quotientVertexEquivBool e₀).symm`. -/
@[simp, grind =] theorem IsSegmentAction.quotientVertexEquivBool_symm_apply {T : GTree.{u, v} G}
    [T.IsSegmentAction] (e₀ : T.E) (b : Bool) :
    (IsSegmentAction.quotientVertexEquivBool e₀).symm b =
      (T.toSerreGraph.quotientHom G).mapV (cond b (T.tgt e₀) (T.src e₀)) := (rfl)

/-- `IsSegmentAction.quotientVertexEquivBool e₀` maps the orbit of `T.src e₀` to `false`. -/
@[simp, grind =] theorem IsSegmentAction.quotientVertexEquivBool_src {T : GTree.{u, v} G}
    [T.IsSegmentAction] (e₀ : T.E) :
    IsSegmentAction.quotientVertexEquivBool e₀
      ((T.toSerreGraph.quotientHom G).mapV (T.src e₀)) = false :=
  (IsSegmentAction.quotientVertexEquivBool e₀).apply_symm_apply false

/-- `IsSegmentAction.quotientVertexEquivBool e₀` maps the orbit of `T.tgt e₀` to `true`. -/
@[simp, grind =] theorem IsSegmentAction.quotientVertexEquivBool_tgt {T : GTree.{u, v} G}
    [T.IsSegmentAction] (e₀ : T.E) :
    IsSegmentAction.quotientVertexEquivBool e₀
      ((T.toSerreGraph.quotientHom G).mapV (T.tgt e₀)) = true :=
  (IsSegmentAction.quotientVertexEquivBool e₀).apply_symm_apply true

/-- The quotient graph of a segment `G`-tree has exactly `2` vertices. -/
@[simp, grind =] theorem IsSegmentAction.card_quotientVertex (T : GTree.{u, v} G)
    [T.IsSegmentAction] : Nat.card (T.toSerreGraph.quotientGraph G).V = 2 := by
  obtain ⟨e₀⟩ := IsSegmentAction.nonempty_dart (T := T)
  rw [Nat.card_congr (IsSegmentAction.quotientVertexEquivBool e₀), Nat.card_eq_fintype_card,
    Fintype.card_bool]
namespace IsLoopAction
/-- The quotient vertex set of a loop `G`-tree is a subsingleton. -/
instance subsingleton_quotientVertex (T : GTree.{u, v} G) [T.IsLoopAction] :
    Subsingleton (T.toSerreGraph.quotientGraph G).V :=
  ⟨fun q₁ q₂ ↦ by
    obtain ⟨x, rfl⟩ := T.toSerreGraph.quotientHom_mapV_surjective G q₁
    obtain ⟨y, rfl⟩ := T.toSerreGraph.quotientHom_mapV_surjective G q₂
    exact (T.toSerreGraph.quotientHom_mapV_eq_iff G).mpr (MulAction.exists_smul_eq G x y)⟩
end IsLoopAction
/-- The quotient graph of a loop `G`-tree has exactly `1` vertex. -/
@[simp, grind =] theorem IsLoopAction.card_quotientVertex (T : GTree.{u, v} G) [T.IsLoopAction] :
    Nat.card (T.toSerreGraph.quotientGraph G).V = 1 := by
  have : Nonempty (T.toSerreGraph.quotientGraph G).V :=
    ⟨(T.toSerreGraph.quotientHom G).mapV (Classical.arbitrary T.V)⟩
  exact Nat.card_unique
end Dichotomy

/-! ### Converse structure theorem for segment `G`-trees -/
namespace IsSegmentAction
section PushoutAux
variable {G : Type w} [Group G] {T : GTree.{u, v} G}
private def pushoutFactorHom (e₀ : T.E) : ∀ b : SerreGraph.segment.V,
    (GraphOfGroups.segment (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
      (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
      (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)).vertexGroup b →* G :=
  Bool.rec (motive := fun b : SerreGraph.segment.V ↦
      (GraphOfGroups.segment (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
        (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
        (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)).vertexGroup b →* G)
    (MulAction.stabilizer G (T.src e₀)).subtype (MulAction.stabilizer G (T.tgt e₀)).subtype

private theorem pushoutFactorHom_comm (e₀ : T.E) : ∀ b : SerreGraph.segment.V,
    (pushoutFactorHom e₀ b).comp (GraphOfGroups.segmentMaps
      (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
      (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
      (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _) b) =
      (MulAction.stabilizer G e₀).subtype :=
  Bool.rec (by rw [GraphOfGroups.segmentMaps_false]; rfl)
    (by rw [GraphOfGroups.segmentMaps_true]; rfl)

private noncomputable def pushoutToGroup (e₀ : T.E) :
    Monoid.PushoutI (GraphOfGroups.segmentMaps (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
      (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
      (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)) →* G :=
  Monoid.PushoutI.lift (pushoutFactorHom e₀) (MulAction.stabilizer G e₀).subtype
    (pushoutFactorHom_comm e₀)

private noncomputable def pushoutVertexHom (e₀ : T.E) :
    ∀ b : Bool, ↥(MulAction.stabilizer G (cond b (T.tgt e₀) (T.src e₀))) →*
      Monoid.PushoutI (GraphOfGroups.segmentMaps (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
        (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
        (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)) :=
  Bool.rec (motive := fun b : Bool ↦ ↥(MulAction.stabilizer G (cond b (T.tgt e₀) (T.src e₀))) →* _)
    (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps
      (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
      (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
      (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _))
      (false : SerreGraph.segment.V))
    (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps
      (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
      (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
      (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _))
      (true : SerreGraph.segment.V))

private theorem pushoutVertexHom_congr (e₀ : T.E) {b₁ b₂ : Bool} (hb : b₁ = b₂)
    (x : ↥(MulAction.stabilizer G (cond b₁ (T.tgt e₀) (T.src e₀))))
    (y : ↥(MulAction.stabilizer G (cond b₂ (T.tgt e₀) (T.src e₀)))) (hxy : x.1 = y.1) :
    pushoutVertexHom e₀ b₁ x = pushoutVertexHom e₀ b₂ y := by
  cases hb; exact congrArg _ (Subtype.ext hxy)

private theorem pushoutVertexHom_false_eq_true (e₀ : T.E) (c₀ : ↥(MulAction.stabilizer G e₀)) :
    pushoutVertexHom e₀ false (Subgroup.inclusion (T.stabilizer_dart_le_src e₀) c₀) =
      pushoutVertexHom e₀ true (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀) c₀) := by
  have hb0 := Monoid.PushoutI.of_apply_eq_base (GraphOfGroups.segmentMaps
    (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
    (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
    (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _))
    (false : SerreGraph.segment.V) c₀
  have hb1 := Monoid.PushoutI.of_apply_eq_base (GraphOfGroups.segmentMaps
    (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
    (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
    (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _))
    (true : SerreGraph.segment.V) c₀
  rw [GraphOfGroups.segmentMaps_false] at hb0; rw [GraphOfGroups.segmentMaps_true] at hb1
  exact hb0.trans hb1.symm

private theorem pushoutToGroup_of (e₀ : T.E) (b : SerreGraph.segment.V)
    (x : (GraphOfGroups.segment (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
      (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
      (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)).vertexGroup b) :
    pushoutToGroup e₀ (Monoid.PushoutI.of b x) = match b, x with | false, a | true, a => a.1 :=
  (Monoid.PushoutI.lift_of (pushoutFactorHom e₀) (MulAction.stabilizer G e₀).subtype
    (pushoutFactorHom_comm e₀) x).trans (by cases b <;> rfl)

private theorem pushoutToGroup_vertexHom (e₀ : T.E) (b : Bool)
    (x : ↥(MulAction.stabilizer G (cond b (T.tgt e₀) (T.src e₀)))) :
    pushoutToGroup e₀ (pushoutVertexHom e₀ b x) = x.1 := by
  cases b <;> [exact pushoutToGroup_of e₀ (false : SerreGraph.segment.V) x;
    exact pushoutToGroup_of e₀ (true : SerreGraph.segment.V) x]
end PushoutAux
section Converse
variable {G : Type w} [Group G] {T : GTree.{u, v} G} [T.IsSegmentAction]
private theorem quotientDartEquivBool_src (e₀ : T.E) (d : (T.toSerreGraph.quotientGraph G).E) :
    quotientVertexEquivBool e₀ ((T.toSerreGraph.quotientGraph G).src d) =
      quotientDartEquivBool e₀ d := by
  obtain ⟨b, rfl⟩ := (quotientDartEquivBool e₀).symm.surjective d
  rw [(quotientDartEquivBool e₀).apply_symm_apply]
  cases b <;> simp [quotientDartEquivBool_symm_apply, (T.toSerreGraph.quotientHom G).map_src]

private noncomputable def univSpanningTree (e₀ : T.E) :
    (T.toSerreGraph.quotientGraph G).SpanningTree :=
  SerreGraph.spanningTreeOfIsTree <| by
    let φ : (T.toSerreGraph.quotientGraph G).Hom SerreGraph.segment :=
      ⟨quotientVertexEquivBool e₀, quotientDartEquivBool e₀,
        fun d ↦ (quotientDartEquivBool_src e₀ d).symm, quotientDartEquivBool_rev e₀⟩
    have hred : ∀ {u w} (p : (T.toSerreGraph.quotientGraph G).Path u w),
        SerreGraph.Path.IsReduced _ p →
        SerreGraph.Path.IsReduced SerreGraph.segment (φ.toPrefunctor.mapPath p) := by
      intro u w p hp; induction p with
      | nil => exact SerreGraph.Path.isReduced_nil _ _
      | cons q f ih =>
        cases q with
        | nil => exact SerreGraph.Path.isReduced_toPath _ _
        | cons q' f' =>
          rw [SerreGraph.Path.isReduced_cons_cons] at hp
          rw [Prefunctor.mapPath_cons, Prefunctor.mapPath_cons, SerreGraph.Path.isReduced_cons_cons]
          exact ⟨ih hp.1, fun hrev ↦ hp.2 ((quotientDartEquivBool e₀).injective
            ((hrev : _ = !(_)).trans (quotientDartEquivBool_rev e₀ f'.1).symm))⟩
    refine (T.toSerreGraph.quotientGraph G).isTree_iff.mpr
      ⟨T.toSerreGraph.quotientGraph_connected G T.isTree.connected,
        (T.toSerreGraph.quotientGraph G).isAcyclic_iff.mpr fun u p hp ↦ ?_⟩
    have hnil := (SerreGraph.segment.isAcyclic_iff.mp SerreGraph.segment_isTree.isAcyclic) _ _
      (hred p hp)
    cases p; exacts [rfl, absurd (congrArg Quiver.Path.length hnil) (by simp)]

private noncomputable def segmentQuotientLift (e₀ : T.E) :
    SerreGraph.QuotientLift T.toSerreGraph G (univSpanningTree e₀) where
  liftV q := cond (quotientVertexEquivBool e₀ q) (T.tgt e₀) (T.src e₀)
  liftDart d := cond (quotientDartEquivBool e₀ d) (T.rev e₀) e₀
  γ _ := 1
  mapV_liftV := (quotientVertexEquivBool e₀).symm_apply_apply
  mapE_liftDart := (quotientDartEquivBool e₀).symm_apply_apply
  liftDart_rev d := by rw [quotientDartEquivBool_rev]; cases quotientDartEquivBool e₀ d <;> simp
  tgt_liftDart d := by
    rw [one_smul, (T.toSerreGraph.quotientGraph G).tgt_def d, T.tgt_def, quotientDartEquivBool_src,
      quotientDartEquivBool_rev]
    cases quotientDartEquivBool e₀ d <;> simp
  γ_eq_one_of_mem _ _ := rfl

private theorem quotientToPushout_rel (e₀ : T.E) (d : (T.toSerreGraph.quotientGraph G).E)
    (c : (segmentQuotientLift e₀).quotientGraphOfGroups.edgeGroup
      ((T.toSerreGraph.quotientGraph G).toGeomEdge d)) :
    (1 : Monoid.PushoutI (GraphOfGroups.segmentMaps
        (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
        (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
        (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _))) *
      pushoutVertexHom e₀ (quotientVertexEquivBool e₀ _)
        ((segmentQuotientLift e₀).quotientGraphOfGroups.ω d c) * 1⁻¹ =
      pushoutVertexHom e₀ (quotientVertexEquivBool e₀ _)
        ((segmentQuotientLift e₀).quotientGraphOfGroups.α d c) := by
  simp only [one_mul, inv_one, mul_one]
  have hsrc := quotientDartEquivBool_src e₀ d
  have htgt : quotientVertexEquivBool e₀ ((T.toSerreGraph.quotientGraph G).tgt d) =
      !(quotientDartEquivBool e₀ d) := by
    rw [(T.toSerreGraph.quotientGraph G).tgt_def d, quotientDartEquivBool_src,
      quotientDartEquivBool_rev]
  have hc : c.1 ∈ MulAction.stabilizer G ((segmentQuotientLift e₀).liftDart d) :=
    SetLike.mem_coe.mp
      (congrArg SetLike.coe ((segmentQuotientLift e₀).edgeStabilizer_toGeomEdge d) ▸ c.2)
  dsimp only [segmentQuotientLift] at hc
  have hω : (((segmentQuotientLift e₀).quotientGraphOfGroups.ω d c :
      (segmentQuotientLift e₀).quotientGraphOfGroups.vertexGroup _).1) = c.1 := by
    rw [(segmentQuotientLift e₀).quotientGraphOfGroups_ω_coe d c]; simp [segmentQuotientLift]
  have hα : (((segmentQuotientLift e₀).quotientGraphOfGroups.α d c :
      (segmentQuotientLift e₀).quotientGraphOfGroups.vertexGroup _).1) = c.1 := by
    rw [(segmentQuotientLift e₀).quotientGraphOfGroups_α_coe d c]; simp [segmentQuotientLift]
  cases hd : quotientDartEquivBool e₀ d
  · rw [hd] at hc
    exact (pushoutVertexHom_congr e₀ (by rw [htgt, hd]; rfl) _ _ hω).trans
      ((pushoutVertexHom_false_eq_true e₀ ⟨c.1, hc⟩).symm.trans
        (pushoutVertexHom_congr e₀ (hsrc.trans hd) _ _ hα).symm)
  · rw [hd] at hc
    have hrev := SerreGraph.IsGraphAction.stabilizer_rev (Γ := T.toSerreGraph) (G := G) e₀
    exact (pushoutVertexHom_congr e₀ (by rw [htgt, hd]; rfl) _ _ hω).trans
      ((pushoutVertexHom_false_eq_true e₀ ⟨c.1, hrev ▸ hc⟩).trans
        (pushoutVertexHom_congr e₀ (hsrc.trans hd) _ _ hα).symm)

private noncomputable def quotientToPushout (e₀ : T.E) :
    GraphOfGroups.π₁Tree (segmentQuotientLift e₀).quotientGraphOfGroups
      (univSpanningTree e₀).darts →*
      Monoid.PushoutI (GraphOfGroups.segmentMaps (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
        (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
        (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)) :=
  GraphOfGroups.π₁Tree.lift (fun q ↦ pushoutVertexHom e₀ (quotientVertexEquivBool e₀ q))
    (fun _ ↦ 1) (fun _ _ ↦ rfl) (fun _ ↦ inv_one.symm) (quotientToPushout_rel e₀)

private theorem quotientToPushout_fromGroup_of (e₀ : T.E) (b : Bool)
    (a : ↥(MulAction.stabilizer G (cond b (T.tgt e₀) (T.src e₀)))) :
    quotientToPushout e₀ ((segmentQuotientLift e₀).fromGroup T.isTree a.1) =
      pushoutVertexHom e₀ b a := by
  let q := (quotientVertexEquivBool e₀).symm b
  have hq : quotientVertexEquivBool e₀ q = b := (quotientVertexEquivBool e₀).apply_symm_apply b
  have hstab : MulAction.stabilizer G (cond b (T.tgt e₀) (T.src e₀)) =
      MulAction.stabilizer G ((segmentQuotientLift e₀).liftV q) := by
    dsimp only [segmentQuotientLift]; rw [hq]
  let a' : (segmentQuotientLift e₀).quotientGraphOfGroups.vertexGroup q :=
    ⟨a.1, SetLike.mem_coe.mp (congrArg SetLike.coe hstab ▸ a.2)⟩
  rw [show a.1 = a'.1 from rfl, (segmentQuotientLift e₀).fromGroup_stabilizer_liftV T.isTree q a']
  exact (GraphOfGroups.π₁Tree.lift_of _ _ _ _ _ q a').trans
    (pushoutVertexHom_congr e₀ hq ⟨a'.1, a'.2⟩ a rfl)

/-- **Converse Structure Theorem for Segment `G`-Trees**: for any segment `G`-tree `T` and dart
`e₀ : T.E`, the inclusions `G_{e₀} ↪ G_{src e₀}` and `G_{e₀} ↪ G_{tgt e₀}` induce an explicit
isomorphism `G_{src e₀} ∗_{G_{e₀}} G_{tgt e₀} ≃* G`. -/
noncomputable def pushoutIEquiv (e₀ : T.E) :
    Monoid.PushoutI (GraphOfGroups.segmentMaps (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
      (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
      (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)) ≃* G :=
  MonoidHom.toMulEquiv (pushoutToGroup e₀)
    ((quotientToPushout e₀).comp ((segmentQuotientLift e₀).fromGroup T.isTree))
    (by
      have : Nonempty SerreGraph.segment.V := ⟨false⟩
      refine Monoid.PushoutI.hom_ext_nonempty fun b ↦ ?_
      cases b
      · refine @MonoidHom.ext ↥(MulAction.stabilizer G (T.src e₀)) _ _ _ _ _ fun a ↦ ?_
        let b₀ : SerreGraph.segment.V := false
        change quotientToPushout e₀ ((segmentQuotientLift e₀).fromGroup T.isTree
          (pushoutToGroup e₀ (Monoid.PushoutI.of b₀ a))) = pushoutVertexHom e₀ false a
        rw [pushoutToGroup_of e₀ b₀ a]; exact quotientToPushout_fromGroup_of e₀ false a
      · refine @MonoidHom.ext ↥(MulAction.stabilizer G (T.tgt e₀)) _ _ _ _ _ fun b ↦ ?_
        let b₁ : SerreGraph.segment.V := true
        change quotientToPushout e₀ ((segmentQuotientLift e₀).fromGroup T.isTree
          (pushoutToGroup e₀ (Monoid.PushoutI.of b₁ b))) = pushoutVertexHom e₀ true b
        rw [pushoutToGroup_of e₀ b₁ b]; exact quotientToPushout_fromGroup_of e₀ true b)
    (MonoidHom.ext fun g ↦ by
      have hcomp : (pushoutToGroup e₀).comp (quotientToPushout e₀) =
          (segmentQuotientLift e₀).toGroup :=
        GraphOfGroups.π₁Tree.hom_ext
          (fun q ↦ MonoidHom.ext fun x ↦ by
            have hq := GraphOfGroups.π₁Tree.lift_of (T := (univSpanningTree e₀).darts)
              (fun q' ↦ pushoutVertexHom e₀ (quotientVertexEquivBool e₀ q')) (fun _ ↦ 1)
              (fun _ _ ↦ rfl) (fun _ ↦ inv_one.symm) (quotientToPushout_rel e₀) q x
            change pushoutToGroup e₀ (quotientToPushout e₀ _) = (segmentQuotientLift e₀).toGroup _
            rw [(segmentQuotientLift e₀).toGroup_of]
            exact (congrArg (pushoutToGroup e₀) hq).trans
              (pushoutToGroup_vertexHom e₀ (quotientVertexEquivBool e₀ q) ⟨x.1, x.2⟩))
          (fun d ↦ by
            have hd : d ∈ (univSpanningTree e₀).darts := Set.mem_univ d
            change pushoutToGroup e₀ (quotientToPushout e₀ _) = (segmentQuotientLift e₀).toGroup _
            rw [GraphOfGroups.π₁Tree.edge_eq_one hd, map_one, map_one, map_one])
      exact (DFunLike.congr_fun hcomp ((segmentQuotientLift e₀).fromGroup T.isTree g)).trans
        ((segmentQuotientLift e₀).toGroup_fromGroup T.isTree g))

/-- On the source stabilizer factor (`false`), `pushoutIEquiv e₀` evaluates to the ambient
coercion. -/
@[simp, grind =] theorem pushoutIEquiv_of_false (e₀ : T.E)
    (a : ↥(MulAction.stabilizer G (T.src e₀))) :
    pushoutIEquiv e₀ (Monoid.PushoutI.of (G := (GraphOfGroups.segment
      (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
      (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
      (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)).vertexGroup) false a) =
      a.1 :=
  let b₀ : SerreGraph.segment.V := false; pushoutToGroup_of e₀ b₀ a

/-- On the target stabilizer factor (`true`), `pushoutIEquiv e₀` evaluates to the ambient
coercion. -/
@[simp, grind =] theorem pushoutIEquiv_of_true (e₀ : T.E)
    (b : ↥(MulAction.stabilizer G (T.tgt e₀))) :
    pushoutIEquiv e₀ (Monoid.PushoutI.of (G := (GraphOfGroups.segment
      (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
      (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
      (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)).vertexGroup) true b) =
      b.1 :=
  let b₁ : SerreGraph.segment.V := true; pushoutToGroup_of e₀ b₁ b

/-- On the amalgamated dart-stabilizer factor, `pushoutIEquiv e₀` evaluates to the ambient
coercion. -/
@[simp, grind =] theorem pushoutIEquiv_base (e₀ : T.E) (c : ↥(MulAction.stabilizer G e₀)) :
    pushoutIEquiv e₀ (Monoid.PushoutI.base (GraphOfGroups.segmentMaps
      (Subgroup.inclusion (T.stabilizer_dart_le_src e₀))
      (Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀))
      (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)) c) = c.1 :=
  Monoid.PushoutI.lift_base (pushoutFactorHom e₀) (MulAction.stabilizer G e₀).subtype
    (pushoutFactorHom_comm e₀) c
end Converse
end IsSegmentAction
end TauCeti.GTree

/-! ### Amalgamated free products `Monoid.PushoutI` and their Bass–Serre segment trees -/
namespace Monoid.PushoutI
section BassSerre
open TauCeti
variable {A B : Type w} {C : Type x} [Group A] [Group B] [Group C]
  (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g)
private def segSpanTree : SerreGraph.segment.SpanningTree :=
  SerreGraph.spanningTreeOfIsTree SerreGraph.segment_isTree

private theorem segSpanTree_nonempty : segSpanTree.darts.Nonempty :=
  ⟨(false : SerreGraph.segment.E), Set.mem_univ _⟩

/-- Canonical isomorphism between `A ∗_C B` and the fundamental group of `GraphOfGroups.segment`
based at `a₀ : SerreGraph.segment.V`. -/
@[expose] noncomputable def segmentPiOneEquiv (a₀ : SerreGraph.segment.V) :
    Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg) ≃*
      GraphOfGroups.π₁ (GraphOfGroups.segment f g hf hg) a₀ :=
  (GraphOfGroups.π₁Tree.equivPushoutI f g hf hg
    ⟨(false : SerreGraph.segment.E), Set.mem_univ _⟩).symm.trans
    ((SerreGraph.spanningTreeOfIsTree SerreGraph.segment_isTree).π₁Equivπ₁Tree a₀
      (GraphOfGroups.segment f g hf hg)).symm

private theorem segmentPiOneEquiv_of_src (d₀ : SerreGraph.segment.E)
    (a : (GraphOfGroups.segment f g hf hg).vertexGroup (SerreGraph.segment.src d₀)) :
    segmentPiOneEquiv f g hf hg (SerreGraph.segment.src d₀)
      (Monoid.PushoutI.of (SerreGraph.segment.src d₀) a) = GraphOfGroups.π₁.vertexHom .nil a :=
  (congrArg (segSpanTree.π₁Equivπ₁Tree (SerreGraph.segment.src d₀) _).symm
    (GraphOfGroups.π₁Tree.equivPushoutI_symm_of segSpanTree_nonempty _ a)).trans
    (SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_of_base segSpanTree _ _ a)

private theorem segmentPiOneEquiv_of_tgt (d₀ : SerreGraph.segment.E) (hd₀ : d₀ = false)
    (b : (GraphOfGroups.segment f g hf hg).vertexGroup (SerreGraph.segment.tgt d₀)) :
    segmentPiOneEquiv f g hf hg (SerreGraph.segment.src d₀)
      (Monoid.PushoutI.of (SerreGraph.segment.tgt d₀) b) =
      GraphOfGroups.π₁.vertexHom
        (Quiver.Path.nil.cons (GraphOfGroups.Letter.dart (SerreGraph.segment.dart d₀))) b := by
  have h1 := (congrArg (segSpanTree.π₁Equivπ₁Tree (SerreGraph.segment.src d₀) _).symm
    (GraphOfGroups.π₁Tree.equivPushoutI_symm_of segSpanTree_nonempty _ b)).trans
    (SerreGraph.SpanningTree.π₁Equivπ₁Tree_symm_of segSpanTree _ _ _ b)
  have hofDart : GraphOfGroups.Path.ofDart (𝔸 := GraphOfGroups.segment f g hf hg)
      (SerreGraph.segment.dart d₀) =
      Quiver.Path.nil.cons (GraphOfGroups.Letter.dart (SerreGraph.segment.dart d₀)) := by
    simpa only [Quiver.Path.nil_comp] using GraphOfGroups.Path.comp_ofDart
      (Quiver.Path.nil : (GraphOfGroups.segment f g hf hg).Path
        ⟨SerreGraph.segment.src d₀⟩ ⟨SerreGraph.segment.src d₀⟩) (SerreGraph.segment.dart d₀)
  have hpath := ((congrArg (GraphOfGroups.Path.ofGraphPath (GraphOfGroups.segment f g hf hg))
    (segSpanTree.path_src_tgt (e := d₀) (Set.mem_univ _))).trans
    (GraphOfGroups.Path.ofGraphPath_toPath (GraphOfGroups.segment f g hf hg)
      (SerreGraph.segment.dart d₀))).trans hofDart
  subst hd₀; exact h1.trans (congrArg (fun p ↦ GraphOfGroups.π₁.vertexHom p b) hpath)

/-- Bass–Serre tree of `GraphOfGroups.segment f g hf hg` at `a₀`, pulled back to `A ∗_C B`. -/
@[expose] noncomputable def bassSerreGTreeAt (a₀ : SerreGraph.segment.V) :
    GTree (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) :=
  ((GraphOfGroups.segment f g hf hg).bassSerreGTree a₀).comap
    (segmentPiOneEquiv f g hf hg a₀).toMonoidHom

/-- **The Bass–Serre Segment Tree of an Amalgamated Free Product `A ∗_C B`**: transports the
Bass–Serre tree of `GraphOfGroups.segment f g hf hg` at `false` along the canonical isomorphism with
`Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)`. -/
@[expose] noncomputable def bassSerreGTree :
    GTree (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) :=
  bassSerreGTreeAt f g hf hg (false : SerreGraph.segment.V)

private noncomputable def bassSerreDartAt (a₀ : SerreGraph.segment.V) (e : SerreGraph.segment.E)
    (p : (GraphOfGroups.segment f g hf hg).Path ⟨a₀⟩ ⟨SerreGraph.segment.src e⟩) :
    (bassSerreGTreeAt f g hf hg a₀).E :=
  ((GraphOfGroups.segment f g hf hg).bassSerreGTree a₀).toComapE
    (segmentPiOneEquiv f g hf hg a₀).toMonoidHom
    ((GraphOfGroups.segment f g hf hg).bassSerreDartMk a₀ e p)

private noncomputable def bassSerreVertexAt (a₀ v : SerreGraph.segment.V)
    (p : (GraphOfGroups.segment f g hf hg).Path ⟨a₀⟩ ⟨v⟩) :
    (bassSerreGTreeAt f g hf hg a₀).V :=
  ((GraphOfGroups.segment f g hf hg).bassSerreGTree a₀).toComapV
    (segmentPiOneEquiv f g hf hg a₀).toMonoidHom
    ((GraphOfGroups.segment f g hf hg).bassSerreVertexMk a₀ p)

/-- Canonical forward base dart of `Monoid.PushoutI.bassSerreGTree f g hf hg`. -/
noncomputable def bassSerreBaseDart : (bassSerreGTree f g hf hg).E :=
  bassSerreDartAt f g hf hg (false : SerreGraph.segment.V) (false : SerreGraph.segment.E) .nil

/-- Left base vertex `src (bassSerreBaseDart f g hf hg)` of `Monoid.PushoutI.bassSerreGTree`. -/
noncomputable def bassSerreLeftVertex : (bassSerreGTree f g hf hg).V :=
  bassSerreVertexAt f g hf hg (false : SerreGraph.segment.V) (false : SerreGraph.segment.V) .nil

/-- Right base vertex `tgt (bassSerreBaseDart f g hf hg)` of `Monoid.PushoutI.bassSerreGTree`. -/
noncomputable def bassSerreRightVertex : (bassSerreGTree f g hf hg).V :=
  bassSerreVertexAt f g hf hg (false : SerreGraph.segment.V) (true : SerreGraph.segment.V)
    (Quiver.Path.nil.cons (GraphOfGroups.Letter.dart
      (SerreGraph.segment.dart (false : SerreGraph.segment.E))))

/-- The source vertex of `bassSerreBaseDart f g hf hg` is `bassSerreLeftVertex f g hf hg`. -/
@[simp, grind =] theorem bassSerreGTree_src_baseDart :
    (bassSerreGTree f g hf hg).src (bassSerreBaseDart f g hf hg) = bassSerreLeftVertex f g hf hg :=
  (GraphOfGroups.segment f g hf hg).bassSerreGraph_src_mk
    (false : SerreGraph.segment.V) (false : SerreGraph.segment.E) .nil

/-- The target vertex of `bassSerreBaseDart f g hf hg` is `bassSerreRightVertex f g hf hg`. -/
@[simp, grind =] theorem bassSerreGTree_tgt_baseDart :
    (bassSerreGTree f g hf hg).tgt (bassSerreBaseDart f g hf hg) = bassSerreRightVertex f g hf hg :=
  (GraphOfGroups.segment f g hf hg).bassSerreGraph_tgt_mk
    (false : SerreGraph.segment.V) (false : SerreGraph.segment.E) .nil

private theorem stabilizer_bassSerreVertexAt {a₀ v : SerreGraph.segment.V}
    (p : (GraphOfGroups.segment f g hf hg).Path ⟨a₀⟩ ⟨v⟩) :
    MulAction.stabilizer (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg))
      (bassSerreVertexAt f g hf hg a₀ v p) =
      ((GraphOfGroups.π₁.vertexHom p).range).comap
        (segmentPiOneEquiv f g hf hg a₀).toMonoidHom := by
  let T₀ := (GraphOfGroups.segment f g hf hg).bassSerreGTree a₀
  let e₀ := segmentPiOneEquiv f g hf hg a₀
  refine (GTree.stabilizer_comap T₀ e₀.toMonoidHom
    (bassSerreVertexAt f g hf hg a₀ v p : (T₀.comap e₀.toMonoidHom).V)).trans
    (congrArg (Subgroup.comap e₀.toMonoidHom) ?_)
  ext γ
  exact ((GraphOfGroups.segment f g hf hg).mem_stabilizer_bassSerreGTree_vertex_iff a₀ _ γ).trans
    (SetLike.ext_iff.mp ((GraphOfGroups.segment f g hf hg).stabilizer_bassSerreVertexMk a₀ p) γ)

/-- Stabilizer of `bassSerreLeftVertex f g hf hg` is `(Monoid.PushoutI.of false).range`. -/
@[simp, grind =] theorem stabilizer_bassSerreLeftVertex :
    MulAction.stabilizer (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg))
      (bassSerreLeftVertex f g hf hg) =
      MonoidHom.range (G := A)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false) := by
  let d₀ : SerreGraph.segment.E := false
  refine (stabilizer_bassSerreVertexAt f g hf hg
    (a₀ := SerreGraph.segment.src d₀) (v := SerreGraph.segment.src d₀) .nil).trans ?_
  ext x; simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MonoidHom.mem_range]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (segmentPiOneEquiv f g hf hg (SerreGraph.segment.src d₀)).injective
      ((segmentPiOneEquiv_of_src f g hf hg d₀ a).trans ha)⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, ha ▸ (segmentPiOneEquiv_of_src f g hf hg d₀ a).symm⟩⟩

/-- Stabilizer of `bassSerreRightVertex f g hf hg` is `(Monoid.PushoutI.of true).range`. -/
@[simp, grind =] theorem stabilizer_bassSerreRightVertex :
    MulAction.stabilizer (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg))
      (bassSerreRightVertex f g hf hg) =
      MonoidHom.range (G := B)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true) := by
  let d₀ : SerreGraph.segment.E := false
  refine (stabilizer_bassSerreVertexAt f g hf hg
    (a₀ := SerreGraph.segment.src d₀) (v := SerreGraph.segment.tgt d₀)
    (Quiver.Path.nil.cons (GraphOfGroups.Letter.dart (SerreGraph.segment.dart d₀)))).trans ?_
  ext x; simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MonoidHom.mem_range]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, (segmentPiOneEquiv f g hf hg (SerreGraph.segment.src d₀)).injective
      ((segmentPiOneEquiv_of_tgt f g hf hg d₀ rfl b).trans hb)⟩,
    fun ⟨b, hb⟩ ↦ ⟨b, hb ▸ (segmentPiOneEquiv_of_tgt f g hf hg d₀ rfl b).symm⟩⟩

private theorem of_false_apply_eq_base (c : C) :
    Monoid.PushoutI.of (G := (GraphOfGroups.segment f g hf hg).vertexGroup)
        (φ := GraphOfGroups.segmentMaps f g hf hg) false (f c) =
      Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg) c :=
  let v₀ : SerreGraph.segment.V := false
  (congrArg (Monoid.PushoutI.of v₀)
    (DFunLike.congr_fun (GraphOfGroups.segmentMaps_false f g hf hg).symm c)).trans
    (Monoid.PushoutI.of_apply_eq_base (GraphOfGroups.segmentMaps f g hf hg) v₀ c)

private theorem of_true_apply_eq_base (c : C) :
    Monoid.PushoutI.of (G := (GraphOfGroups.segment f g hf hg).vertexGroup)
        (φ := GraphOfGroups.segmentMaps f g hf hg) true (g c) =
      Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg) c :=
  let v₁ : SerreGraph.segment.V := true
  (congrArg (Monoid.PushoutI.of v₁)
    (DFunLike.congr_fun (GraphOfGroups.segmentMaps_true f g hf hg).symm c)).trans
    (Monoid.PushoutI.of_apply_eq_base (GraphOfGroups.segmentMaps f g hf hg) v₁ c)

/-- The base dart of `Monoid.PushoutI.bassSerreGTree f g hf hg` has stabilizer equal to the
amalgamated subgroup `(Monoid.PushoutI.base _).range`. -/
@[simp, grind =] theorem stabilizer_bassSerreBaseDart :
    MulAction.stabilizer (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg))
      (bassSerreBaseDart f g hf hg) =
      (Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg)).range := by
  let d₀ : SerreGraph.segment.E := false; let v₀ : SerreGraph.segment.V := SerreGraph.segment.src d₀
  let T₀ := (GraphOfGroups.segment f g hf hg).bassSerreGTree v₀
  let e₀ := segmentPiOneEquiv f g hf hg v₀
  let p₀ : (GraphOfGroups.segment f g hf hg).Path ⟨v₀⟩ ⟨SerreGraph.segment.src d₀⟩ := .nil
  have h1 := GTree.stabilizer_comap_dart T₀ e₀.toMonoidHom
    (bassSerreBaseDart f g hf hg : (T₀.comap e₀.toMonoidHom).E)
  have h2 : MulAction.stabilizer (GraphOfGroups.π₁ (GraphOfGroups.segment f g hf hg) v₀)
      (T₀.ofComapE e₀.toMonoidHom (bassSerreBaseDart f g hf hg)) =
      (GraphOfGroups.π₁.edgeHom d₀ p₀).range := by
    ext γ
    exact ((GraphOfGroups.segment f g hf hg).mem_stabilizer_bassSerreGTree_dart_iff v₀ _ γ).trans
      (SetLike.ext_iff.mp ((GraphOfGroups.segment f g hf hg).stabilizer_bassSerreDartMk v₀ d₀ p₀) γ)
  refine h1.trans ((congrArg (Subgroup.comap e₀.toMonoidHom) h2).trans ?_)
  ext x; simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MonoidHom.mem_range]
  have hα := GraphOfGroups.segment_α_false f g hf hg
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, e₀.injective ?_⟩, fun ⟨c, hx⟩ ↦ ⟨c, ?_⟩⟩
  · rw [← of_false_apply_eq_base f g hf hg c]
    exact (segmentPiOneEquiv_of_src f g hf hg d₀
        (f c : (GraphOfGroups.segment f g hf hg).vertexGroup v₀)).trans
      ((congrArg (GraphOfGroups.π₁.vertexHom .nil) (DFunLike.congr_fun hα.symm c)).trans hc)
  · subst hx; rw [← of_false_apply_eq_base f g hf hg c]
    exact ((segmentPiOneEquiv_of_src f g hf hg d₀
        (f c : (GraphOfGroups.segment f g hf hg).vertexGroup v₀)).trans
      (congrArg (GraphOfGroups.π₁.vertexHom .nil) (DFunLike.congr_fun hα c).symm)).symm

/-- `Monoid.PushoutI.bassSerreGTree f g hf hg` is a segment action for `A ∗_C B`. -/
instance instIsSegmentActionBassSerreGTree :
    (bassSerreGTree f g hf hg).IsSegmentAction where
  nonempty_dart := ⟨bassSerreBaseDart f g hf hg⟩
  pretransitive_geomEdge := ⟨fun x y ↦ by
    let v₀ : SerreGraph.segment.V := false
    let T₀ := (GraphOfGroups.segment f g hf hg).bassSerreGTree v₀
    let e₀ := segmentPiOneEquiv f g hf hg v₀
    obtain ⟨d₁, rfl⟩ := (bassSerreGTree f g hf hg).toGeomEdge_surjective x
    obtain ⟨d₂, rfl⟩ := (bassSerreGTree f g hf hg).toGeomEdge_surjective y
    let g₁ := T₀.ofComapE e₀.toMonoidHom d₁; let g₂ := T₀.ofComapE e₀.toMonoidHom d₂
    let u₁ := ((GraphOfGroups.segment f g hf hg).bassSerrePathProj v₀).mapE g₁
    let u₂ := ((GraphOfGroups.segment f g hf hg).bassSerrePathProj v₀).mapE g₂
    have hsmul : ∀ (γ : GraphOfGroups.π₁ (GraphOfGroups.segment f g hf hg) v₀) (g₀ : T₀.E),
        γ • g₁ = g₀ → e₀.symm γ • d₁ = T₀.toComapE e₀.toMonoidHom g₀ := fun γ g₀ hγ ↦
      (GTree.comap_smul_dart T₀ e₀.toMonoidHom (e₀.symm γ) d₁).trans <| by
        change T₀.toComapE e₀.toMonoidHom (e₀ (e₀.symm γ) • g₁) = _; rw [e₀.apply_symm_apply, hγ]
    have hu : u₁ = u₂ ∨ u₁ = SerreGraph.segment.rev u₂ := by
      cases u₁ <;> cases u₂ <;> first | exact .inl rfl | exact .inr rfl
    rcases hu with hsame | hrev
    · obtain ⟨γ, hγ⟩ := ((GraphOfGroups.segment f g hf hg).orbit_bassSerreGTree_dart_eq_iff
        v₀ g₁ g₂).mpr hsame
      exact ⟨e₀.symm γ, (GTree.smul_toGeomEdge_def (e₀.symm γ) d₁).trans
        (congrArg (bassSerreGTree f g hf hg).toGeomEdge (hsmul γ g₂ hγ))⟩
    · obtain ⟨γ, hγ⟩ := ((GraphOfGroups.segment f g hf hg).orbit_bassSerreGTree_dart_eq_iff
        v₀ g₁ (T₀.rev g₂)).mpr
        (hrev.trans (((GraphOfGroups.segment f g hf hg).bassSerrePathProj v₀).map_rev g₂).symm)
      refine ⟨e₀.symm γ, (GTree.smul_toGeomEdge_def (e₀.symm γ) d₁).trans
        (((bassSerreGTree f g hf hg).toGeomEdge_eq_toGeomEdge_iff).mpr (.inr ?_))⟩
      rw [hsmul γ (T₀.rev g₂) hγ]; exact ((bassSerreGTree f g hf hg).rev_rev d₂).symm⟩
  smul_src_ne_tgt x d h := by
    let v₀ : SerreGraph.segment.V := false
    let T₀ := (GraphOfGroups.segment f g hf hg).bassSerreGTree v₀
    let e₀ := segmentPiOneEquiv f g hf hg v₀; let gd := T₀.ofComapE e₀.toMonoidHom d
    have hsmul : ((e₀ x • T₀.src gd : T₀.V) :
        ((GraphOfGroups.segment f g hf hg).bassSerrePathGraph v₀).V) =
        e₀ x • ((GraphOfGroups.segment f g hf hg).bassSerrePathGraph v₀).src gd :=
      (GraphOfGroups.segment f g hf hg).bassSerreToAut_smul_vertex v₀ (e₀ x) _
    have hproj := congrArg ((GraphOfGroups.segment f g hf hg).bassSerrePathProj v₀).mapV
      ((hsmul.symm.trans h).trans (rfl : _ = ((GraphOfGroups.segment f g hf hg).bassSerrePathGraph
        v₀).tgt gd))
    rw [GraphOfGroups.bassSerreProj_mapV_smul,
      ← ((GraphOfGroups.segment f g hf hg).bassSerrePathProj v₀).map_src gd,
      ← SerreGraph.Hom.map_tgt
        ((GraphOfGroups.segment f g hf hg).bassSerrePathGraph v₀) _ gd] at hproj
    exact SerreGraph.segment_isTree.isAcyclic.src_ne_tgt _ hproj

/-- **Global Fixed-Point Criterion for Amalgamated Free Products**: `A ∗_C B` fixes a vertex of its
Bass–Serre tree if and only if `f.range = ⊤` or `g.range = ⊤`. -/
@[simp, grind =] theorem isEllipticSubgroup_top_bassSerreGTree_iff :
    (bassSerreGTree f g hf hg).IsEllipticSubgroup ⊤ ↔ f.range = ⊤ ∨ g.range = ⊤ := by
  let v₀ : SerreGraph.segment.V := false; let v₁ : SerreGraph.segment.V := true
  let R₀ : Subgroup (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) :=
    (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) v₀).range
  let R₁ : Subgroup (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) :=
    (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) v₁).range
  have hφ : ∀ b : SerreGraph.segment.V,
      Function.Injective (GraphOfGroups.segmentMaps f g hf hg b) := fun b ↦ by
    cases b <;> [rw [GraphOfGroups.segmentMaps_false]; rw [GraphOfGroups.segmentMaps_true]] <;>
      assumption
  have hinf : R₀ ⊓ R₁ = (Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg)).range :=
    Monoid.PushoutI.inf_of_range_eq_base_range
      (φ := GraphOfGroups.segmentMaps f g hf hg) hφ (i := v₀) (j := v₁) Bool.false_ne_true
  have hsup : R₀ ⊔ R₁ = ⊤ := eq_top_iff.mpr fun x _ ↦ Monoid.PushoutI.induction_on x
    (fun b m ↦ by cases b; exacts [Subgroup.mem_sup_left ⟨m, rfl⟩, Subgroup.mem_sup_right ⟨m, rfl⟩])
    (fun c ↦ by rw [← of_false_apply_eq_base f g hf hg c]; exact Subgroup.mem_sup_left ⟨f c, rfl⟩)
    (fun _ _ hx hy ↦ mul_mem hx hy)
  have hconj : ∀ {S : Subgroup (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg))} {x},
      S.map (MulAut.conj x).toMonoidHom = ⊤ → S = ⊤ := fun {S x} h ↦
    eq_top_iff.mpr fun z _ ↦ by
      obtain ⟨y, hy, hyz⟩ := Subgroup.mem_map.mp (h.symm ▸ Subgroup.mem_top (MulAut.conj x z))
      exact (MulAut.conj x).injective hyz ▸ hy
  rw [GTree.isEllipticSubgroup_iff]; refine ⟨fun ⟨v, hv⟩ ↦ ?_, ?_⟩
  · have hstab := top_unique hv
    rcases GTree.exists_smul_src_or_tgt_of_pretransitive (bassSerreBaseDart f g hf hg) v with
      ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [bassSerreGTree_src_baseDart, MulAction.stabilizer_smul_eq_stabilizer_map_conj,
        stabilizer_bassSerreLeftVertex] at hstab
      refine .inr (eq_top_iff.mpr fun b _ ↦ ?_)
      obtain ⟨c, hc⟩ : Monoid.PushoutI.of v₁ b ∈
          (Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg)).range :=
        hinf ▸ ⟨(hconj hstab : R₀ = ⊤).symm ▸ Subgroup.mem_top _, ⟨b, rfl⟩⟩
      exact ⟨c, Monoid.PushoutI.of_injective hφ v₁ ((of_true_apply_eq_base f g hf hg c).trans hc)⟩
    · rw [bassSerreGTree_tgt_baseDart, MulAction.stabilizer_smul_eq_stabilizer_map_conj,
        stabilizer_bassSerreRightVertex] at hstab
      refine .inl (eq_top_iff.mpr fun a _ ↦ ?_)
      obtain ⟨c, hc⟩ : Monoid.PushoutI.of v₀ a ∈
          (Monoid.PushoutI.base (GraphOfGroups.segmentMaps f g hf hg)).range :=
        hinf ▸ ⟨⟨a, rfl⟩, (hconj hstab : R₁ = ⊤).symm ▸ Subgroup.mem_top _⟩
      exact ⟨c, Monoid.PushoutI.of_injective hφ v₀ ((of_false_apply_eq_base f g hf hg c).trans hc)⟩
  · rintro (hf_top | hg_top)
    · refine ⟨bassSerreRightVertex f g hf hg, ?_⟩
      rw [stabilizer_bassSerreRightVertex, top_le_iff]
      refine (sup_eq_right.mpr fun _ ⟨a, hx⟩ ↦ ?_).symm.trans hsup
      subst hx; obtain ⟨c, rfl⟩ : a ∈ f.range := hf_top.symm ▸ Subgroup.mem_top _
      exact ⟨g c, (of_true_apply_eq_base f g hf hg c).trans
        (of_false_apply_eq_base f g hf hg c).symm⟩
    · refine ⟨bassSerreLeftVertex f g hf hg, ?_⟩
      rw [stabilizer_bassSerreLeftVertex, top_le_iff]
      refine (sup_eq_left.mpr fun _ ⟨b, hx⟩ ↦ ?_).symm.trans hsup
      subst hx; obtain ⟨c, rfl⟩ : b ∈ g.range := hg_top.symm ▸ Subgroup.mem_top _
      exact ⟨f c, (of_false_apply_eq_base f g hf hg c).trans
        (of_true_apply_eq_base f g hf hg c).symm⟩

/-- When both amalgamated inclusions have proper image (`f.range ≠ ⊤` and `g.range ≠ ⊤`),
`A ∗_C B` fixes no vertex of `Monoid.PushoutI.bassSerreGTree f g hf hg`. -/
theorem not_isEllipticSubgroup_top_bassSerreGTree_of_ne_top
    {f : C →* A} {g : C →* B} {hf : Function.Injective f} {hg : Function.Injective g}
    (hf_ne : f.range ≠ ⊤) (hg_ne : g.range ≠ ⊤) :
    ¬ (bassSerreGTree f g hf hg).IsEllipticSubgroup ⊤ := by
  rw [isEllipticSubgroup_top_bassSerreGTree_iff]; exact not_or.mpr ⟨hf_ne, hg_ne⟩
end BassSerre
end Monoid.PushoutI

/-! ### Non-vacuity and separation witnesses for segment and loop actions -/
namespace TauCeti.GTree
section Witnesses
/-- Positive witness for `IsLoopAction`: `GTree.line` is a loop action for `Multiplicative ℤ`. -/
instance instIsLoopActionLine : GTree.line.IsLoopAction where
  nonempty_dart := ⟨((0 : ℤ), true)⟩
  pretransitive_geomEdge := ⟨fun x y ↦ by
    obtain ⟨⟨k₁, b₁⟩, rfl⟩ := GTree.line.toGeomEdge_surjective x
    obtain ⟨⟨k₂, b₂⟩, rfl⟩ := GTree.line.toGeomEdge_surjective y
    let mkPos : ℤ → GTree.line.E := (·, true)
    have ht : ∀ k b, GTree.line.toGeomEdge ((k, b) : GTree.line.E) =
        GTree.line.toGeomEdge (mkPos k) :=
      fun k b ↦ by cases b; exacts [GTree.line.toGeomEdge_eq_toGeomEdge_iff.mpr (.inr rfl), rfl]
    rw [ht k₁ b₁, ht k₂ b₂]; refine ⟨Multiplicative.ofAdd (k₂ - k₁), ?_⟩
    rw [smul_toGeomEdge_def (T := GTree.line), line_smul_dart]
    exact congrArg (fun n ↦ GTree.line.toGeomEdge (mkPos n)) (sub_add_cancel k₂ k₁)⟩
  pretransitive_vertex := ⟨fun x y ↦
    ⟨Multiplicative.ofAdd (SerreGraph.lineVertexEquiv y - SerreGraph.lineVertexEquiv x),
      SerreGraph.lineVertexEquiv.injective (by
        rw [lineVertexEquiv_line_smul]; exact sub_add_cancel _ _)⟩⟩

/-- `Multiplicative ℤ` is nontrivial and `GTree.line` satisfies `IsLoopAction` and
`¬ IsSegmentAction`. -/
theorem isLoopAction_and_not_isSegmentAction_line :
    Nontrivial (Multiplicative ℤ) ∧ GTree.line.IsLoopAction ∧ ¬ GTree.line.IsSegmentAction :=
  ⟨inferInstance, inferInstance, fun h ↦
    not_isSegmentAction_and_isLoopAction GTree.line ⟨h, inferInstance⟩⟩

/-- Separation witness on `Multiplicative (ZMod 2) ∗ Multiplicative (ZMod 2)` satisfying
`IsSegmentAction`, `¬ IsLoopAction`, and `¬ IsEllipticSubgroup ⊤`. -/
theorem exists_nontrivial_isSegmentAction_and_not_isLoopAction :
    ∃ (G : Type) (_ : Group G) (T : GTree.{0, 0} G),
      Nontrivial G ∧ T.IsSegmentAction ∧ ¬ T.IsLoopAction ∧ ¬ T.IsEllipticSubgroup ⊤ := by
  let f : PUnit.{1} →* Multiplicative (ZMod 2) := 1
  have hf : Function.Injective f := Function.injective_of_subsingleton _
  let v0 : SerreGraph.segment.V := false
  let g0 : (GraphOfGroups.segment f f hf hf).vertexGroup v0 := Multiplicative.ofAdd (1 : ZMod 2)
  have hg0 : g0 ≠ 1 := fun h ↦ one_ne_zero (Multiplicative.toAdd.congr_arg h : (1 : ZMod 2) = 0)
  have hφ : ∀ b : SerreGraph.segment.V,
      Function.Injective (GraphOfGroups.segmentMaps f f hf hf b) := fun b ↦ by
    cases b <;> [rw [GraphOfGroups.segmentMaps_false]; rw [GraphOfGroups.segmentMaps_true]] <;>
      exact hf
  have hNotTop : f.range ≠ ⊤ := fun htop ↦ by
    obtain ⟨⟨⟩, hu⟩ : Multiplicative.ofAdd (1 : ZMod 2) ∈ f.range := htop.symm ▸ Subgroup.mem_top _
    exact hg0 hu.symm
  exact ⟨_, inferInstance, Monoid.PushoutI.bassSerreGTree f f hf hf,
    ⟨⟨Monoid.PushoutI.of v0 g0, 1, fun h ↦
      hg0 (Monoid.PushoutI.of_injective hφ v0 (h.trans (map_one _).symm))⟩⟩,
    inferInstance, fun hloop ↦ not_isSegmentAction_and_isLoopAction _ ⟨inferInstance, hloop⟩,
    Monoid.PushoutI.not_isEllipticSubgroup_top_bassSerreGTree_of_ne_top hNotTop hNotTop⟩
end Witnesses
end TauCeti.GTree
end
