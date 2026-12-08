module

public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Directed Subdivisions, Congruence Subdivisions, and Orientation Bridges

Directed subdivision models and congruence-constrained directed and undirected subdivisions for
`Digraph V` and `SimpleGraph V`, on `TauCeti.ArrowWalk`, `Digraph.Copy`,
`Digraph.IsOrientationOf`, `SimpleGraph.toDigraph`, and `SimpleGraph.IsTopologicalMinorModel`.

## Main declarations

- `Digraph.IsSubdivisionModel`, `Digraph.ContainsSubdivision`, `.isLoopless`,
  `Digraph.IsCongruenceSubdivisionModel`, `Digraph.HasCongruenceSubdivision`,
  `Digraph.ContainsSubdivision.hasCongruenceSubdivision_one`, `Digraph.Copy.isSubdivisionModel`,
  `Digraph.IsSubdivisionModel.{refl,comp_copy,mono,of_le,induce_image,reverse,comp}`,
  `Digraph.ContainsSubdivision.trans`, `Digraph.Iso.containsSubdivision_iff_{left,right}`,
  `Digraph.IsCongruenceSubdivisionModel.insert_arc_of_induce`.
- `SimpleGraph.IsCongruenceTopologicalMinorModel`, `SimpleGraph.HasCongruenceTopologicalMinor`,
  `SimpleGraph.IsCongruenceTopologicalMinorModel.of_unsymmetrized`,
  `Digraph.IsOrientationOf.simpleGraph_isCongruenceTopologicalMinorModel`,
  `SimpleGraph.hasCongruenceTopologicalMinor_of_forall_isOrientationOf`.
- Witnesses: `Digraph.hasCongruenceSubdivision_directedCycle_two_three`,
  `Digraph.not_containsSubdivision_directedCycle_two_bot_fin3`,
  `SimpleGraph.hasCongruenceTopologicalMinor_completeGraph_fin2_fin3`,
  `SimpleGraph.not_hasCongruenceTopologicalMinor_completeGraph_fin2_bot_fin3`.
-/

public section

namespace Digraph
section Helpers
variable {U W V : Type*}

private lemma length_comp_arrowWalk {Q : U → U → Type*} {a b c : U}
    (p : TauCeti.ArrowWalk Q a b) (q : TauCeti.ArrowWalk Q b c) :
    (p.comp q).length = p.length + q.length := @Quiver.Path.length_comp U ⟨Q⟩ a b p c q

private def reverseArrowWalk {D : Digraph V} {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk D.AdjHom u v → TauCeti.ArrowWalk D.reverse.AdjHom v u
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    ((TauCeti.ArrowWalk.nil _).cons ⟨reverse_adj.mpr e.down⟩).comp (reverseArrowWalk p)

private lemma length_reverseArrowWalk {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : (reverseArrowWalk p).length = p.length := by
  induction p with | nil => rfl | @cons _ _ q _ ih =>
    change (((TauCeti.ArrowWalk.nil _).cons _).comp (reverseArrowWalk q)).length = _ + 1
    rw [length_comp_arrowWalk, ih]; exact Nat.add_comm _ _

private lemma vertices_reverseArrowWalk {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (reverseArrowWalk p).vertices = p.vertices.reverse := by
  induction p with | nil => rfl | @cons _ _ q e ih =>
    change (((TauCeti.ArrowWalk.nil _).cons _).comp (reverseArrowWalk q)).vertices =
      (TauCeti.ArrowWalk.cons q e).vertices.reverse
    rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

private def expandArrowWalk {H : Digraph W} {D : Digraph V} {c : W → V}
    (Q : ∀ ⦃x y : W⦄, H.Adj x y → TauCeti.ArrowWalk D.AdjHom (c x) (c y)) {x : W} :
    ∀ {y : W}, TauCeti.ArrowWalk H.AdjHom x y → TauCeti.ArrowWalk D.AdjHom (c x) (c y)
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (expandArrowWalk Q p).comp (Q e.down)

private lemma length_expandArrowWalk_pos {H : Digraph W} {D : Digraph V} {c : W → V}
    {Q : ∀ ⦃x y : W⦄, H.Adj x y → TauCeti.ArrowWalk D.AdjHom (c x) (c y)}
    (hQ : ∀ ⦃x y : W⦄ (h : H.Adj x y), 0 < (Q h).length) {x y : W}
    (p : TauCeti.ArrowWalk H.AdjHom x y) (hp : 0 < p.length) : 0 < (expandArrowWalk Q p).length :=
  match p with
  | @Quiver.Path.nil _ .(_) _ => absurd hp (Nat.lt_irrefl 0)
  | @Quiver.Path.cons _ .(_) _ _ _ q e => by
    change 0 < ((expandArrowWalk Q q).comp (Q e.down)).length; rw [length_comp_arrowWalk]
    exact Nat.lt_of_lt_of_le (hQ e.down) (Nat.le_add_left _ _)

private lemma mem_vertices_expandArrowWalk {H : Digraph W} {D : Digraph V} {c : W → V}
    (Q : ∀ ⦃x y : W⦄, H.Adj x y → TauCeti.ArrowWalk D.AdjHom (c x) (c y)) {x : W} :
    ∀ {y : W} (p : TauCeti.ArrowWalk H.AdjHom x y) {z : V},
      z ∈ (expandArrowWalk Q p).vertices ↔ z = c x ∨
        ∃ (a b : W) (hab : H.Adj a b), ⟨a, b, ⟨hab⟩⟩ ∈ p.arrows ∧ z ∈ (Q hab).vertices
  | _, @Quiver.Path.nil _ .(_) _, z => by simp [expandArrowWalk, TauCeti.ArrowWalk.arrows_nil]
  | _, @Quiver.Path.cons _ .(_) _ y w p e, z => by
    have ih := mem_vertices_expandArrowWalk Q (x := x) p (z := z)
    have hend : (expandArrowWalk Q p).vertices.dropLast ++ [c y] =
        (expandArrowWalk Q p).vertices :=
      @Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ _ _ (expandArrowWalk Q p)
    have hstart := @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ (Q e.down)
    dsimp [expandArrowWalk]
    rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append, TauCeti.ArrowWalk.arrows_cons]
    refine ⟨fun h ↦ h.elim (fun hz ↦ (ih.mp (hend ▸ List.mem_append_left _ hz)).imp id
        fun ⟨a, b, hab, ha, hza⟩ ↦ ⟨a, b, hab, List.mem_append_left _ ha, hza⟩)
      (fun hz ↦ Or.inr ⟨y, w, e.down, List.mem_append_right _ (List.mem_singleton_self _), hz⟩),
      ?_⟩
    rintro (rfl | ⟨a, b, hab, ha, hza⟩)
    · have hx := ih.mpr (Or.inl rfl); rw [← hend, List.mem_append, List.mem_singleton] at hx
      exact hx.elim Or.inl fun hxy ↦ Or.inr (by rw [hxy]; exact hstart)
    · rw [List.mem_append, List.mem_singleton] at ha; rcases ha with ha | heq
      · have hz' := ih.mpr (Or.inr ⟨a, b, hab, ha, hza⟩)
        rw [← hend, List.mem_append, List.mem_singleton] at hz'
        exact hz'.elim Or.inl fun hzy ↦ Or.inr (by rw [hzy]; exact hstart)
      · obtain ⟨rfl, heq'⟩ := Sigma.mk.inj_iff.mp heq
        obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq heq'); exact Or.inr hza

private lemma mem_dropLast_vertices_of_isPath {D : Digraph V} {x y z : V}
    {q : TauCeti.ArrowWalk D.AdjHom x y} (hq : q.IsPath) (hz : z ∈ q.vertices.dropLast) :
    z ∈ q.vertices ∧ z ≠ y := by
  have hc : q.vertices.dropLast ++ [y] = q.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ _ _ q
  have hnd : (q.vertices.dropLast ++ [y]).Nodup := by
    rw [hc]; exact (TauCeti.ArrowWalk.isPath_def _).mp hq
  exact ⟨by rw [← hc]; exact List.mem_append_left _ hz, fun hzy ↦
    (List.nodup_append.mp hnd).2.2 z hz y (List.mem_singleton_self y) hzy⟩

private lemma target_mem_vertices_of_mem_arrows {H : Digraph W} {x y a b : W}
    {p : TauCeti.ArrowWalk H.AdjHom x y} {e : H.AdjHom a b} (he : ⟨a, b, e⟩ ∈ p.arrows) :
    b ∈ p.vertices := List.mem_of_mem_tail <| by
  rw [← TauCeti.ArrowWalk.map_target_arrows p]
  exact List.mem_map_of_mem (f := fun t : Σ u v, H.AdjHom u v ↦ t.2.1) he

private lemma isPath_expandArrowWalk {H : Digraph W} {D : Digraph V} {c : W → V}
    (hc : Function.Injective c)
    {Q : ∀ ⦃x y : W⦄, H.Adj x y → TauCeti.ArrowWalk D.AdjHom (c x) (c y)}
    (hQ_path : ∀ ⦃x y : W⦄ (h : H.Adj x y), (Q h).IsPath)
    (hQ_avoid : ∀ ⦃x y : W⦄ (h : H.Adj x y) (w : W), c w ∈ (Q h).vertices → w = x ∨ w = y)
    (hQ_disj : ∀ ⦃x₁ y₁ x₂ y₂ : W⦄ (h₁ : H.Adj x₁ y₁) (h₂ : H.Adj x₂ y₂),
      (x₁, y₁) ≠ (x₂, y₂) → ∀ z ∈ (Q h₁).vertices, z ∈ (Q h₂).vertices →
        (z = c x₁ ∨ z = c y₁) ∧ (z = c x₂ ∨ z = c y₂)) {x : W} :
    ∀ {y : W} {p : TauCeti.ArrowWalk H.AdjHom x y}, p.IsPath → (expandArrowWalk Q p).IsPath
  | _, @Quiver.Path.nil _ .(_) _, _ => by simp [expandArrowWalk]
  | _, @Quiver.Path.cons _ .(_) _ y w p e, hp => by
    have hw_not_mem := TauCeti.ArrowWalk.IsPath.target_notMem_vertices_of_cons hp
    have hexp := isPath_expandArrowWalk hc hQ_path hQ_avoid hQ_disj
      (TauCeti.ArrowWalk.IsPath.of_cons hp)
    dsimp [expandArrowWalk]
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_comp, List.nodup_append]
    have hnd : ((expandArrowWalk Q p).vertices.dropLast ++ [c y]).Nodup := by
      rw [@Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ _ _ (expandArrowWalk Q p)]
      exact (TauCeti.ArrowWalk.isPath_def _).mp hexp
    refine ⟨(List.nodup_append.mp hnd).1, (TauCeti.ArrowWalk.isPath_def _).mp (hQ_path e.down),
      ?_⟩
    intro z hz₁ z' hz₂ hzz'; subst hzz'
    obtain ⟨hz₁_vert, hz_ne_cy⟩ := mem_dropLast_vertices_of_isPath hexp hz₁
    rw [mem_vertices_expandArrowWalk Q (x := x) p] at hz₁_vert
    rcases hz₁_vert with rfl | ⟨a, b, hab, ha, hza⟩
    · rcases hQ_avoid e.down x hz₂ with rfl | rfl
      exacts [hz_ne_cy rfl, hw_not_mem (@Quiver.Path.start_mem_vertices W ⟨H.AdjHom⟩ _ _ p)]
    · have hb_mem := target_mem_vertices_of_mem_arrows (H := H) (p := p) ha
      have ha_mem := TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows (Q := H.AdjHom) p ha
      obtain ⟨hz_ab, hz_yw⟩ := hQ_disj hab e.down
        (fun heq ↦ hw_not_mem ((Prod.mk.inj heq).2 ▸ hb_mem)) z hza hz₂
      have hz_cw := hz_yw.resolve_left hz_ne_cy
      exact hz_ab.elim (fun h ↦ hw_not_mem (hc (hz_cw.symm.trans h) ▸ ha_mem))
        (fun h ↦ hw_not_mem (hc (hz_cw.symm.trans h) ▸ hb_mem))

private lemma not_isPath_pos_loop {D : Digraph V} {v : V}
    {p : TauCeti.ArrowWalk D.AdjHom v v} (hp : p.IsPath) (hlen : 0 < p.length) : False :=
  match p with
  | @Quiver.Path.nil _ .(_) _ => Nat.lt_irrefl 0 hlen
  | @Quiver.Path.cons _ .(_) _ _ _ q e => (TauCeti.ArrowWalk.IsPath.target_notMem_vertices_of_cons
      (Q := D.AdjHom) (p := q) (e := e) hp) (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ q)

private lemma arrowWalk_bot_length_zero {x y : V}
    (p : TauCeti.ArrowWalk (⊥ : Digraph V).AdjHom x y) : p.length = 0 := by
  cases p with | nil => rfl | cons _ e => exact False.elim e.down

end Helpers

section DirectedSubdivisionDefs
variable {U W V : Type*}

/-- An injective map `b : W → V` extends to a *directed subdivision model* of `F` in `D` if
every arc `(u, v)` of `F` is realized by a positive-length simple directed path `P h` in `D`
from `b u` to `b v` whose internal vertices avoid `b(W)` and are pairwise disjoint across arcs.
-/
def IsSubdivisionModel (F : Digraph W) (D : Digraph V) (b : W → V) : Prop :=
  Function.Injective b ∧ ∃ P : ∀ ⦃u v : W⦄, F.Adj u v → TauCeti.ArrowWalk D.AdjHom (b u) (b v),
    (∀ ⦃u v : W⦄ (h : F.Adj u v), (P h).IsPath) ∧
    (∀ ⦃u v : W⦄ (h : F.Adj u v), 0 < (P h).length) ∧
    (∀ ⦃u v : W⦄ (h : F.Adj u v) (w : W), b w ∈ (P h).vertices → w = u ∨ w = v) ∧
    ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : F.Adj u₁ v₁) (h₂ : F.Adj u₂ v₂), (u₁, v₁) ≠ (u₂, v₂) →
      ∀ z ∈ (P h₁).vertices, z ∈ (P h₂).vertices → (z = b u₁ ∨ z = b v₁) ∧ (z = b u₂ ∨ z = b v₂)

/-- Definitional unfolding of `Digraph.IsSubdivisionModel`. -/
theorem isSubdivisionModel_def (F : Digraph W) (D : Digraph V) (b : W → V) :
    F.IsSubdivisionModel D b = (Function.Injective b ∧ ∃ P : ∀ ⦃u v : W⦄, F.Adj u v →
      TauCeti.ArrowWalk D.AdjHom (b u) (b v), (∀ ⦃u v : W⦄ (h : F.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : F.Adj u v), 0 < (P h).length) ∧ (∀ ⦃u v : W⦄ (h : F.Adj u v) (w : W),
        b w ∈ (P h).vertices → w = u ∨ w = v) ∧ ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : F.Adj u₁ v₁)
        (h₂ : F.Adj u₂ v₂), (u₁, v₁) ≠ (u₂, v₂) → ∀ z ∈ (P h₁).vertices, z ∈ (P h₂).vertices →
          (z = b u₁ ∨ z = b v₁) ∧ (z = b u₂ ∨ z = b v₂)) := (rfl)

/-- Characterization of `Digraph.IsSubdivisionModel`. -/
@[simp, grind =] theorem isSubdivisionModel_iff (F : Digraph W) (D : Digraph V) (b : W → V) :
    F.IsSubdivisionModel D b ↔ Function.Injective b ∧ ∃ P : ∀ ⦃u v : W⦄, F.Adj u v →
      TauCeti.ArrowWalk D.AdjHom (b u) (b v), (∀ ⦃u v : W⦄ (h : F.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : F.Adj u v), 0 < (P h).length) ∧ (∀ ⦃u v : W⦄ (h : F.Adj u v) (w : W),
        b w ∈ (P h).vertices → w = u ∨ w = v) ∧ ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : F.Adj u₁ v₁)
        (h₂ : F.Adj u₂ v₂), (u₁, v₁) ≠ (u₂, v₂) → ∀ z ∈ (P h₁).vertices, z ∈ (P h₂).vertices →
          (z = b u₁ ∨ z = b v₁) ∧ (z = b u₂ ∨ z = b v₂) := .rfl

/-- `F.ContainsSubdivision D` holds when `D` contains a directed subdivision of `F`. -/
def ContainsSubdivision (F : Digraph W) (D : Digraph V) : Prop :=
  ∃ b : W → V, F.IsSubdivisionModel D b

/-- Definitional unfolding of `Digraph.ContainsSubdivision`. -/
theorem containsSubdivision_def (F : Digraph W) (D : Digraph V) :
    F.ContainsSubdivision D = ∃ b : W → V, F.IsSubdivisionModel D b := (rfl)

/-- Characterization of `Digraph.ContainsSubdivision`. -/
@[simp, grind =] theorem containsSubdivision_iff (F : Digraph W) (D : Digraph V) :
    F.ContainsSubdivision D ↔ ∃ b : W → V, F.IsSubdivisionModel D b := .rfl

/-- The branch-vertex map of a directed subdivision model is injective. -/
theorem IsSubdivisionModel.injective {F : Digraph W} {D : Digraph V} {b : W → V}
    (hb : F.IsSubdivisionModel D b) : Function.Injective b := hb.1

/-- Any pattern digraph admitting a directed subdivision model in `D` is loopless. -/
theorem IsSubdivisionModel.isLoopless {F : Digraph W} {D : Digraph V} {b : W → V}
    (hb : F.IsSubdivisionModel D b) : F.IsLoopless := by
  rcases hb with ⟨_, P, hpath, hpos, _⟩; exact fun _ hu ↦ not_isPath_pos_loop (hpath hu) (hpos hu)

/-- Any pattern digraph admitting a directed subdivision inside `D` is loopless. -/
theorem ContainsSubdivision.isLoopless {F : Digraph W} {D : Digraph V}
    (h : F.ContainsSubdivision D) : F.IsLoopless := let ⟨_, hb⟩ := h; hb.isLoopless

/-- A directed subdivision model `b : W → V` of `F` in `D` is a *congruence subdivision model*
with residues `r` and moduli `q` if `((P h).length : ℤ) ≡ r ⟨(u, v), h⟩ [ZMOD q ⟨(u, v), h⟩]` for
every arc `h : F.Adj u v`. -/
def IsCongruenceSubdivisionModel (F : Digraph W) (D : Digraph V) (r q : F.arcSet → ℤ)
    (b : W → V) : Prop :=
  Function.Injective b ∧ ∃ P : ∀ ⦃u v : W⦄, F.Adj u v → TauCeti.ArrowWalk D.AdjHom (b u) (b v),
    (∀ ⦃u v : W⦄ (h : F.Adj u v), (P h).IsPath) ∧
    (∀ ⦃u v : W⦄ (h : F.Adj u v), 0 < (P h).length) ∧
    (∀ ⦃u v : W⦄ (h : F.Adj u v) (w : W), b w ∈ (P h).vertices → w = u ∨ w = v) ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : F.Adj u₁ v₁) (h₂ : F.Adj u₂ v₂), (u₁, v₁) ≠ (u₂, v₂) →
      ∀ z ∈ (P h₁).vertices, z ∈ (P h₂).vertices →
        (z = b u₁ ∨ z = b v₁) ∧ (z = b u₂ ∨ z = b v₂)) ∧
    ∀ ⦃u v : W⦄ (h : F.Adj u v), ((P h).length : ℤ) ≡ r ⟨(u, v), h⟩ [ZMOD q ⟨(u, v), h⟩]

/-- Definitional unfolding of `Digraph.IsCongruenceSubdivisionModel`. -/
theorem isCongruenceSubdivisionModel_def (F : Digraph W) (D : Digraph V) (r q : F.arcSet → ℤ)
    (b : W → V) :
    F.IsCongruenceSubdivisionModel D r q b = (Function.Injective b ∧ ∃ P : ∀ ⦃u v : W⦄,
      F.Adj u v → TauCeti.ArrowWalk D.AdjHom (b u) (b v),
      (∀ ⦃u v : W⦄ (h : F.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : F.Adj u v), 0 < (P h).length) ∧
      (∀ ⦃u v : W⦄ (h : F.Adj u v) (w : W), b w ∈ (P h).vertices → w = u ∨ w = v) ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : F.Adj u₁ v₁) (h₂ : F.Adj u₂ v₂), (u₁, v₁) ≠ (u₂, v₂) →
        ∀ z ∈ (P h₁).vertices, z ∈ (P h₂).vertices →
          (z = b u₁ ∨ z = b v₁) ∧ (z = b u₂ ∨ z = b v₂)) ∧
      ∀ ⦃u v : W⦄ (h : F.Adj u v),
        ((P h).length : ℤ) ≡ r ⟨(u, v), h⟩ [ZMOD q ⟨(u, v), h⟩]) := (rfl)

/-- Characterization of `Digraph.IsCongruenceSubdivisionModel`. -/
@[simp, grind =] theorem isCongruenceSubdivisionModel_iff (F : Digraph W) (D : Digraph V)
    (r q : F.arcSet → ℤ) (b : W → V) :
    F.IsCongruenceSubdivisionModel D r q b ↔ Function.Injective b ∧ ∃ P : ∀ ⦃u v : W⦄, F.Adj u v →
      TauCeti.ArrowWalk D.AdjHom (b u) (b v), (∀ ⦃u v : W⦄ (h : F.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : F.Adj u v), 0 < (P h).length) ∧ (∀ ⦃u v : W⦄ (h : F.Adj u v) (w : W),
        b w ∈ (P h).vertices → w = u ∨ w = v) ∧ (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : F.Adj u₁ v₁)
        (h₂ : F.Adj u₂ v₂), (u₁, v₁) ≠ (u₂, v₂) → ∀ z ∈ (P h₁).vertices, z ∈ (P h₂).vertices →
          (z = b u₁ ∨ z = b v₁) ∧ (z = b u₂ ∨ z = b v₂)) ∧ ∀ ⦃u v : W⦄ (h : F.Adj u v),
        ((P h).length : ℤ) ≡ r ⟨(u, v), h⟩ [ZMOD q ⟨(u, v), h⟩] := .rfl

/-- `F.HasCongruenceSubdivision D r q` holds when `D` admits a `(r, q)`-congruence subdivision of
`F`. -/
def HasCongruenceSubdivision (F : Digraph W) (D : Digraph V) (r q : F.arcSet → ℤ) : Prop :=
  ∃ b : W → V, F.IsCongruenceSubdivisionModel D r q b

/-- Definitional unfolding of `Digraph.HasCongruenceSubdivision`. -/
theorem hasCongruenceSubdivision_def (F : Digraph W) (D : Digraph V) (r q : F.arcSet → ℤ) :
    F.HasCongruenceSubdivision D r q =
      ∃ b : W → V, F.IsCongruenceSubdivisionModel D r q b := (rfl)

/-- Characterization of `Digraph.HasCongruenceSubdivision`. -/
@[simp, grind =] theorem hasCongruenceSubdivision_iff (F : Digraph W) (D : Digraph V)
    (r q : F.arcSet → ℤ) :
    F.HasCongruenceSubdivision D r q ↔ ∃ b : W → V, F.IsCongruenceSubdivisionModel D r q b := .rfl

/-- Forgetting congruence constraints extracts a directed subdivision model. -/
theorem IsCongruenceSubdivisionModel.isSubdivisionModel {F : Digraph W} {D : Digraph V}
    {r q : F.arcSet → ℤ} {b : W → V} (hb : F.IsCongruenceSubdivisionModel D r q b) :
    F.IsSubdivisionModel D b :=
  let ⟨hinj, P, hpath, hpos, havoid, hdisj, _⟩ := hb; ⟨hinj, P, hpath, hpos, havoid, hdisj⟩

/-- The branch-vertex map of a congruence subdivision model is injective. -/
theorem IsCongruenceSubdivisionModel.injective {F : Digraph W} {D : Digraph V}
    {r q : F.arcSet → ℤ} {b : W → V} (hb : F.IsCongruenceSubdivisionModel D r q b) :
    Function.Injective b := hb.1

/-- Any pattern digraph admitting a congruence subdivision model is loopless. -/
theorem IsCongruenceSubdivisionModel.isLoopless {F : Digraph W} {D : Digraph V}
    {r q : F.arcSet → ℤ} {b : W → V} (hb : F.IsCongruenceSubdivisionModel D r q b) :
    F.IsLoopless := hb.isSubdivisionModel.isLoopless

/-- Forgetting congruence constraints yields directed subdivision containment. -/
theorem HasCongruenceSubdivision.containsSubdivision {F : Digraph W} {D : Digraph V}
    {r q : F.arcSet → ℤ} (h : F.HasCongruenceSubdivision D r q) : F.ContainsSubdivision D :=
  let ⟨b, hb⟩ := h; ⟨b, hb.isSubdivisionModel⟩

/-- Any pattern digraph admitting a congruence subdivision inside `D` is loopless. -/
theorem HasCongruenceSubdivision.isLoopless {F : Digraph W} {D : Digraph V}
    {r q : F.arcSet → ℤ} (h : F.HasCongruenceSubdivision D r q) : F.IsLoopless :=
  h.containsSubdivision.isLoopless

/-- Any directed subdivision model satisfies arbitrary congruence conditions modulo `1`. -/
theorem IsSubdivisionModel.isCongruenceSubdivisionModel_one {F : Digraph W} {D : Digraph V}
    {b : W → V} (hb : F.IsSubdivisionModel D b) (r : F.arcSet → ℤ) :
    F.IsCongruenceSubdivisionModel D r (fun _ ↦ 1) b :=
  let ⟨hinj, P, hpath, hpos, havoid, hdisj⟩ := hb
  ⟨hinj, P, hpath, hpos, havoid, hdisj, fun _ _ _ ↦ Int.modEq_one⟩

/-- Directed subdivision containment implies congruence subdivision containment modulo `1`. -/
theorem ContainsSubdivision.hasCongruenceSubdivision_one {F : Digraph W} {D : Digraph V}
    (h : F.ContainsSubdivision D) (r : F.arcSet → ℤ) :
    F.HasCongruenceSubdivision D r (fun _ ↦ 1) :=
  let ⟨b, hb⟩ := h; ⟨b, hb.isCongruenceSubdivisionModel_one r⟩

/-- Directed subdivision containment equals congruence subdivision containment modulo `1`. -/
theorem containsSubdivision_iff_hasCongruenceSubdivision_one {F : Digraph W} {D : Digraph V}
    (r : F.arcSet → ℤ) :
    F.ContainsSubdivision D ↔ F.HasCongruenceSubdivision D r (fun _ ↦ 1) :=
  ⟨fun h ↦ h.hasCongruenceSubdivision_one r, fun h ↦ h.containsSubdivision⟩

end DirectedSubdivisionDefs

section StructuralProperties
variable {U W V : Type*}

/-- Every copy of a loopless digraph `F` into `D` induces a subdivision model of length `1`. -/
theorem Copy.isSubdivisionModel {F : Digraph W} {D : Digraph V} (hF : F.IsLoopless)
    (f : F.Copy D) : F.IsSubdivisionModel D f := by
  have hmem : ∀ {x y z : V} (e : D.AdjHom x y),
      z ∈ ((TauCeti.ArrowWalk.nil x).cons e).vertices → z = x ∨ z = y := fun e hz ↦ by
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil] at hz
    simpa [List.concat_eq_append] using hz
  refine ⟨f.injective, fun u v h ↦ (TauCeti.ArrowWalk.nil (f u)).cons ⟨f.map_adj h⟩,
    fun u v h ↦ (TauCeti.ArrowWalk.isPath_def _).mpr ?_, fun _ _ _ ↦ by simp,
    fun u v h w hw ↦ (hmem _ hw).imp (f.injective ·) (f.injective ·),
    fun _ _ _ _ _ _ _ _ hz₁ hz₂ ↦ ⟨hmem _ hz₁, hmem _ hz₂⟩⟩
  rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
  simpa [List.nodup_cons] using f.injective.ne (hF.ne_of_adj h)

/-- Every subgraph copy of a loopless digraph `F` into `D` exhibits a directed subdivision. -/
theorem ContainsCopy.containsSubdivision {F : Digraph W} {D : Digraph V} (hF : F.IsLoopless)
    (h : F.ContainsCopy D) : F.ContainsSubdivision D := let ⟨f⟩ := h; ⟨f, f.isSubdivisionModel hF⟩

/-- Reflexivity of directed subdivision models for loopless digraphs. -/
theorem IsSubdivisionModel.refl {F : Digraph V} (hF : F.IsLoopless) :
    F.IsSubdivisionModel F id := (Copy.id F).isSubdivisionModel hF

/-- Reflexivity of directed subdivision containment for loopless digraphs. -/
theorem ContainsSubdivision.refl {F : Digraph V} (hF : F.IsLoopless) :
    F.ContainsSubdivision F := ⟨id, IsSubdivisionModel.refl hF⟩

/-- Transporting a congruence subdivision model along a host digraph copy `f : D₁.Copy D₂`. -/
theorem IsCongruenceSubdivisionModel.comp_copy {F : Digraph U} {D₁ : Digraph W} {D₂ : Digraph V}
    {r q : F.arcSet → ℤ} {b : U → W} (hb : F.IsCongruenceSubdivisionModel D₁ r q b)
    (f : D₁.Copy D₂) : F.IsCongruenceSubdivisionModel D₂ r q (f ∘ b) := by
  rcases hb with ⟨hinj, P, hpath, hpos, havoid, hdisj, hmod⟩
  refine ⟨f.injective.comp hinj, fun u v h ↦ f.toHom.mapArrowWalk (P h),
    fun u v h ↦ (TauCeti.ArrowWalk.isPath_def _).mpr <| Hom.vertices_mapArrowWalk f.toHom (P h) ▸
      ((TauCeti.ArrowWalk.isPath_def _).mp (hpath h)).map f.injective,
    fun u v h ↦ Hom.length_mapArrowWalk f.toHom (P h) ▸ hpos h,
    fun u v h w hw ↦ ?_, fun u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂ ↦ ?_,
    fun u v h ↦ Hom.length_mapArrowWalk f.toHom (P h) ▸ hmod h⟩
  · rw [Hom.vertices_mapArrowWalk, List.mem_map] at hw
    obtain ⟨x, hx, hfx⟩ := hw; exact havoid h w (f.injective hfx ▸ hx)
  · rw [Hom.vertices_mapArrowWalk, List.mem_map] at hz₁ hz₂
    obtain ⟨x₁, hx₁, rfl⟩ := hz₁; obtain ⟨x₂, hx₂, hx₂₁⟩ := hz₂
    have hx := f.injective hx₂₁; subst hx; obtain ⟨h1, h2⟩ := hdisj h₁ h₂ hne x₂ hx₁ hx₂
    exact ⟨h1.imp (congrArg f) (congrArg f), h2.imp (congrArg f) (congrArg f)⟩

/-- Transporting a directed subdivision model along a host digraph copy `f : D₁.Copy D₂`. -/
theorem IsSubdivisionModel.comp_copy {F : Digraph U} {D₁ : Digraph W} {D₂ : Digraph V}
    {b : U → W} (hb : F.IsSubdivisionModel D₁ b) (f : D₁.Copy D₂) :
    F.IsSubdivisionModel D₂ (f ∘ b) :=
  ((hb.isCongruenceSubdivisionModel_one (fun _ ↦ 0)).comp_copy f).isSubdivisionModel

/-- Congruence subdivision models are monotone in the host digraph (`D₁ ≤ D₂`). -/
theorem IsCongruenceSubdivisionModel.mono {F : Digraph W} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    {r q : F.arcSet → ℤ} {b : W → V} (hb : F.IsCongruenceSubdivisionModel D₁ r q b) :
    F.IsCongruenceSubdivisionModel D₂ r q b := hb.comp_copy (Copy.ofLE hle)

/-- Directed subdivision models are monotone in the host digraph (`D₁ ≤ D₂`). -/
theorem IsSubdivisionModel.mono {F : Digraph W} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {b : W → V}
    (hb : F.IsSubdivisionModel D₁ b) : F.IsSubdivisionModel D₂ b := hb.comp_copy (Copy.ofLE hle)

/-- Directed subdivision containment is monotone in the host digraph (`D₁ ≤ D₂`). -/
theorem ContainsSubdivision.mono {F : Digraph W} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (h : F.ContainsSubdivision D₁) : F.ContainsSubdivision D₂ :=
  let ⟨b, hb⟩ := h; ⟨b, hb.mono hle⟩

/-- Congruence subdivision containment is monotone in the host digraph (`D₁ ≤ D₂`). -/
theorem HasCongruenceSubdivision.mono {F : Digraph W} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    {r q : F.arcSet → ℤ} (h : F.HasCongruenceSubdivision D₁ r q) :
    F.HasCongruenceSubdivision D₂ r q := let ⟨b, hb⟩ := h; ⟨b, hb.mono hle⟩

/-- Restricting a congruence subdivision model of `F₂` to a spanning subdigraph `F₁ ≤ F₂`. -/
theorem IsCongruenceSubdivisionModel.of_le {F₁ F₂ : Digraph W} {D : Digraph V}
    (hle : F₁ ≤ F₂) {r₂ q₂ : F₂.arcSet → ℤ} {b : W → V}
    (hb : F₂.IsCongruenceSubdivisionModel D r₂ q₂ b) :
    F₁.IsCongruenceSubdivisionModel D
      (fun e ↦ r₂ ⟨e.1, hle e.2⟩) (fun e ↦ q₂ ⟨e.1, hle e.2⟩) b :=
  let ⟨hinj, P, hp, hl, ha, hd, hm⟩ := hb
  ⟨hinj, fun _ _ h ↦ P (hle h), fun _ _ h ↦ hp (hle h), fun _ _ h ↦ hl (hle h),
    fun _ _ h w ↦ ha (hle h) w, fun _ _ _ _ h₁ h₂ ↦ hd (hle h₁) (hle h₂), fun _ _ h ↦ hm (hle h)⟩

/-- Restricting a directed subdivision model of `F₂` to a spanning subdigraph `F₁ ≤ F₂`. -/
theorem IsSubdivisionModel.of_le {F₁ F₂ : Digraph W} {D : Digraph V} (hle : F₁ ≤ F₂)
    {b : W → V} (hb : F₂.IsSubdivisionModel D b) : F₁.IsSubdivisionModel D b :=
  ((hb.isCongruenceSubdivisionModel_one (fun _ ↦ 0)).of_le hle).isSubdivisionModel

/-- Restricting directed subdivision containment from `F₂` to `F₁ ≤ F₂`. -/
theorem ContainsSubdivision.of_le {F₁ F₂ : Digraph W} {D : Digraph V} (hle : F₁ ≤ F₂)
    (h : F₂.ContainsSubdivision D) : F₁.ContainsSubdivision D :=
  let ⟨b, hb⟩ := h; ⟨b, hb.of_le hle⟩

/-- Restricting congruence subdivision containment from `F₂` to `F₁ ≤ F₂`. -/
theorem HasCongruenceSubdivision.of_le {F₁ F₂ : Digraph W} {D : Digraph V} (hle : F₁ ≤ F₂)
    {r₂ q₂ : F₂.arcSet → ℤ} (h : F₂.HasCongruenceSubdivision D r₂ q₂) :
    F₁.HasCongruenceSubdivision D (fun e ↦ r₂ ⟨e.1, hle e.2⟩) (fun e ↦ q₂ ⟨e.1, hle e.2⟩) :=
  let ⟨b, hb⟩ := h; ⟨b, hb.of_le hle⟩

/-- Lifting a directed subdivision model in `D.induce S` to `D` via `Subtype.val ∘ b`. -/
theorem IsSubdivisionModel.induce_image {F : Digraph W} {D : Digraph V} {S : Set V}
    {b : W → S} (hb : F.IsSubdivisionModel (D.induce S) b) :
    F.IsSubdivisionModel D (Subtype.val ∘ b) := hb.comp_copy (Copy.induce D S)

/-- Lifting a congruence subdivision model in `D.induce S` to `D` via `Subtype.val ∘ b`. -/
theorem IsCongruenceSubdivisionModel.induce_image {F : Digraph W} {D : Digraph V} {S : Set V}
    {r q : F.arcSet → ℤ} {b : W → S} (hb : F.IsCongruenceSubdivisionModel (D.induce S) r q b) :
    F.IsCongruenceSubdivisionModel D r q (Subtype.val ∘ b) := hb.comp_copy (Copy.induce D S)

/-- Lifting directed subdivision containment from `D.induce S` to `D`. -/
theorem ContainsSubdivision.of_induce {F : Digraph W} {D : Digraph V} {S : Set V}
    (h : F.ContainsSubdivision (D.induce S)) : F.ContainsSubdivision D :=
  let ⟨b, hb⟩ := h; ⟨Subtype.val ∘ b, hb.induce_image⟩

/-- Lifting congruence subdivision containment from `D.induce S` to `D`. -/
theorem HasCongruenceSubdivision.of_induce {F : Digraph W} {D : Digraph V} {S : Set V}
    {r q : F.arcSet → ℤ} (h : F.HasCongruenceSubdivision (D.induce S) r q) :
    F.HasCongruenceSubdivision D r q := let ⟨b, hb⟩ := h; ⟨Subtype.val ∘ b, hb.induce_image⟩

private lemma isSubdivisionModel_comp_iso_left {F₁ : Digraph U} {F₂ : Digraph W} {D : Digraph V}
    (φ : F₁.Iso F₂) {b : W → V} (hb : F₂.IsSubdivisionModel D b) :
    F₁.IsSubdivisionModel D (b ∘ φ) := by
  rcases hb with ⟨hinj, P, hpath, hpos, havoid, hdisj⟩
  refine ⟨hinj.comp φ.injective, fun u v h ↦ P (φ.map_rel_iff.mpr h),
    fun u v h ↦ hpath (φ.map_rel_iff.mpr h), fun u v h ↦ hpos (φ.map_rel_iff.mpr h),
    fun u v h w hw ↦ (havoid (φ.map_rel_iff.mpr h) (φ w) hw).imp (φ.injective ·) (φ.injective ·),
    fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦ hdisj (φ.map_rel_iff.mpr h₁) (φ.map_rel_iff.mpr h₂) fun heq ↦
      hne (Prod.ext (φ.injective (Prod.ext_iff.mp heq).1) (φ.injective (Prod.ext_iff.mp heq).2))⟩

/-- Digraph isomorphism invariance of `Digraph.ContainsSubdivision` in the pattern argument. -/
theorem Iso.containsSubdivision_iff_left {F₁ : Digraph U} {F₂ : Digraph W} {D : Digraph V}
    (φ : F₁.Iso F₂) : F₁.ContainsSubdivision D ↔ F₂.ContainsSubdivision D :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b ∘ φ.symm, isSubdivisionModel_comp_iso_left φ.symm hb⟩,
   fun ⟨b, hb⟩ ↦ ⟨b ∘ φ, isSubdivisionModel_comp_iso_left φ hb⟩⟩

/-- Digraph isomorphism invariance of `Digraph.ContainsSubdivision` in the host argument. -/
theorem Iso.containsSubdivision_iff_right {F : Digraph W} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) : F.ContainsSubdivision D₁ ↔ F.ContainsSubdivision D₂ :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨Copy.ofIso φ ∘ b, hb.comp_copy (Copy.ofIso φ)⟩,
   fun ⟨b, hb⟩ ↦ ⟨Copy.ofIso φ.symm ∘ b, hb.comp_copy (Copy.ofIso φ.symm)⟩⟩

/-- Reversing all arcs in both pattern and host preserves directed subdivision models. -/
theorem IsSubdivisionModel.reverse {F : Digraph W} {D : Digraph V} {b : W → V}
    (hb : F.IsSubdivisionModel D b) : F.reverse.IsSubdivisionModel D.reverse b := by
  rcases hb with ⟨hinj, P, hpath, hpos, havoid, hdisj⟩
  refine ⟨hinj, fun u v h ↦ reverseArrowWalk (P (reverse_adj.mp h)),
    fun u v h ↦ (TauCeti.ArrowWalk.isPath_def _).mpr ?_,
    fun u v h ↦ (length_reverseArrowWalk _).symm ▸ hpos (reverse_adj.mp h),
    fun u v h w hw ↦ ?_, fun u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂ ↦ ?_⟩
  · rw [vertices_reverseArrowWalk, List.nodup_reverse]
    exact (TauCeti.ArrowWalk.isPath_def _).mp (hpath (reverse_adj.mp h))
  · rw [vertices_reverseArrowWalk, List.mem_reverse] at hw
    exact (havoid (reverse_adj.mp h) w hw).symm
  · rw [vertices_reverseArrowWalk, List.mem_reverse] at hz₁ hz₂
    have h := hdisj (reverse_adj.mp h₁) (reverse_adj.mp h₂)
      (fun heq ↦ hne (Prod.ext (Prod.ext_iff.mp heq).2 (Prod.ext_iff.mp heq).1)) z hz₁ hz₂
    exact ⟨h.1.symm, h.2.symm⟩

/-- Reversing all arcs in both pattern and host preserves and reflects subdivision containment. -/
theorem containsSubdivision_reverse_iff {F : Digraph W} {D : Digraph V} :
    F.reverse.ContainsSubdivision D.reverse ↔ F.ContainsSubdivision D :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b, by simpa [reverse_reverse] using hb.reverse⟩,
   fun ⟨b, hb⟩ ↦ ⟨b, hb.reverse⟩⟩

/-- Composition of directed subdivision models. -/
theorem IsSubdivisionModel.comp {F : Digraph U} {H : Digraph W} {D : Digraph V}
    {b : U → W} {c : W → V} (hb : F.IsSubdivisionModel H b) (hc : H.IsSubdivisionModel D c) :
    F.IsSubdivisionModel D (c ∘ b) := by
  have hHloop := hc.isLoopless
  rcases hb with ⟨hb_inj, P, hP_path, hP_pos, hP_avoid, hP_disj⟩
  rcases hc with ⟨hc_inj, Q, hQ_path, hQ_pos, hQ_avoid, hQ_disj⟩
  have hmem_src : ∀ {u v : U} {h : F.Adj u v} {a d : W} {had : H.Adj a d},
      ⟨a, d, ⟨had⟩⟩ ∈ (P h).arrows → a ∈ (P h).vertices ∧ d ∈ (P h).vertices := fun ha ↦
    ⟨TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows (P _) ha,
      target_mem_vertices_of_mem_arrows ha⟩
  have hmem_avoid : ∀ {u v : U} {h : F.Adj u v} {a d : W} {had : H.Adj a d} {w : W},
      ⟨a, d, ⟨had⟩⟩ ∈ (P h).arrows → c w ∈ (Q had).vertices → w ∈ (P h).vertices :=
    fun ha hmw ↦ (hQ_avoid _ _ hmw).elim (· ▸ (hmem_src ha).1) (· ▸ (hmem_src ha).2)
  refine ⟨hc_inj.comp hb_inj, fun _ _ h ↦ expandArrowWalk Q (P h),
    fun _ _ h ↦ isPath_expandArrowWalk hc_inj hQ_path hQ_avoid hQ_disj (hP_path h),
    fun _ _ h ↦ length_expandArrowWalk_pos hQ_pos (P h) (hP_pos h), ?_, ?_⟩
  · intro u v h x hx; rw [mem_vertices_expandArrowWalk Q (P h)] at hx
    exact hx.elim (fun heq ↦ Or.inl (hb_inj (hc_inj heq)))
      fun ⟨_, _, _, ha, hmem⟩ ↦ hP_avoid h x (hmem_avoid ha hmem)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    rw [mem_vertices_expandArrowWalk Q (P h₁)] at hz₁
    rw [mem_vertices_expandArrowWalk Q (P h₂)] at hz₂
    rcases hz₁ with rfl | ⟨a₁, d₁, had₁, ha₁, hz₁_Q⟩
    · exact hz₂.elim (fun heq ↦ ⟨Or.inl rfl, Or.inl heq⟩) fun ⟨_, _, _, ha₂, hz₂_Q⟩ ↦
        ⟨Or.inl rfl, (hP_avoid h₂ u₁ (hmem_avoid ha₂ hz₂_Q)).imp
          (congrArg (c ∘ b)) (congrArg (c ∘ b))⟩
    · rcases hz₂ with rfl | ⟨a₂, d₂, had₂, ha₂, hz₂_Q⟩
      · exact ⟨(hP_avoid h₁ u₂ (hmem_avoid ha₁ hz₁_Q)).imp
          (congrArg (c ∘ b)) (congrArg (c ∘ b)), Or.inl rfl⟩
      · by_cases harc : (a₁, d₁) = (a₂, d₂)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp harc
          have ha₁' := hP_disj h₁ h₂ hne a₁ (hmem_src ha₁).1 (hmem_src ha₂).1
          have hd₁' := hP_disj h₁ h₂ hne d₁ (hmem_src ha₁).2 (hmem_src ha₂).2
          have ha_eq₁ := ha₁'.1.resolve_right ((hP_path h₁).source_ne_target_of_mem_arrows ha₁)
          have ha_eq₂ := ha₁'.2.resolve_right ((hP_path h₂).source_ne_target_of_mem_arrows ha₂)
          have hd_eq₁ := hd₁'.1.resolve_left (ha_eq₁ ▸ (hHloop.ne_of_adj had₁).symm)
          have hd_eq₂ := hd₁'.2.resolve_left (ha_eq₂ ▸ (hHloop.ne_of_adj had₁).symm)
          exact absurd (Prod.ext (hb_inj (ha_eq₁.symm.trans ha_eq₂))
            (hb_inj (hd_eq₁.symm.trans hd_eq₂))) hne
        · obtain ⟨hz_1, hz_2⟩ := hQ_disj had₁ had₂ harc z hz₁_Q hz₂_Q
          obtain ⟨w, rfl, hw₁⟩ : ∃ w : W, z = c w ∧ w ∈ (P h₁).vertices :=
            hz_1.elim (⟨a₁, ·, (hmem_src ha₁).1⟩) (⟨d₁, ·, (hmem_src ha₁).2⟩)
          have hw₂ : w ∈ (P h₂).vertices :=
            hz_2.elim (hc_inj · ▸ (hmem_src ha₂).1) (hc_inj · ▸ (hmem_src ha₂).2)
          obtain ⟨he₁, he₂⟩ := hP_disj h₁ h₂ hne w hw₁ hw₂
          exact ⟨he₁.imp (congrArg c) (congrArg c), he₂.imp (congrArg c) (congrArg c)⟩

/-- Transitivity of directed subdivision containment. -/
@[trans] theorem ContainsSubdivision.trans {F : Digraph U} {H : Digraph W} {D : Digraph V}
    (hFH : F.ContainsSubdivision H) (hHD : H.ContainsSubdivision D) :
    F.ContainsSubdivision D := let ⟨b, hb⟩ := hFH; let ⟨c, hc⟩ := hHD; ⟨c ∘ b, hb.comp hc⟩

/-- **Single-arc extension surgery for congruence subdivisions**: if `F' ≤ F` omits at most one
arc `(u₀, v₀)`, `b : W → S` is a congruence subdivision model of `F'` in `D.induce S`, and `P₀` is
a positive-length simple directed path in `D` from `(b u₀).1` to `(b v₀).1` intersecting `S`
only in `{(b u₀).1, (b v₀).1}` with length satisfying the `(u₀, v₀)` congruence, then
`Subtype.val ∘ b` is a congruence subdivision model of `F` in `D`. -/
theorem IsCongruenceSubdivisionModel.insert_arc_of_induce {F' F : Digraph W} {D : Digraph V}
    {S : Set V} {r q : F.arcSet → ℤ} {b : W → S} {u₀ v₀ : W} (hle : F' ≤ F)
    (hcov : ∀ ⦃u v : W⦄, F.Adj u v → F'.Adj u v ∨ (u = u₀ ∧ v = v₀)) (hf : F.Adj u₀ v₀)
    (hb : F'.IsCongruenceSubdivisionModel (D.induce S)
      (fun e ↦ r ⟨e.1, hle e.2⟩) (fun e ↦ q ⟨e.1, hle e.2⟩) b)
    (P₀ : TauCeti.ArrowWalk D.AdjHom (b u₀).1 (b v₀).1) (hP₀_path : P₀.IsPath)
    (hP₀_pos : 0 < P₀.length)
    (hP₀_avoid : ∀ z ∈ P₀.vertices, z ∈ S → z = (b u₀).1 ∨ z = (b v₀).1)
    (hP₀_mod : (P₀.length : ℤ) ≡ r ⟨(u₀, v₀), hf⟩ [ZMOD q ⟨(u₀, v₀), hf⟩]) :
    F.IsCongruenceSubdivisionModel D r q (Subtype.val ∘ b) := by
  classical
  rcases hb with ⟨hinj, P', hP'_path, hP'_pos, hP'_avoid, hP'_disj, hP'_mod⟩
  let ι : (D.induce S).Hom D := ⟨Subtype.val, fun h ↦ induce_adj.mp h⟩
  let P : ∀ ⦃u v : W⦄, F.Adj u v → TauCeti.ArrowWalk D.AdjHom (b u).1 (b v).1 := fun u v h ↦
    if h' : F'.Adj u v then ι.mapArrowWalk (P' h')
    else have huv := (hcov h).resolve_left h'; huv.1 ▸ huv.2 ▸ P₀
  have hS : ∀ {u v : W} (h' : F'.Adj u v) {z : V},
      z ∈ (ι.mapArrowWalk (P' h')).vertices → z ∈ S := fun {_ _} h' {_} hz ↦ by
    rw [Hom.vertices_mapArrowWalk, List.mem_map] at hz; obtain ⟨x, _, rfl⟩ := hz; exact x.2
  have hA : ∀ {u v : W} (h' : F'.Adj u v) {w : W},
      (b w).1 ∈ (ι.mapArrowWalk (P' h')).vertices → w = u ∨ w = v := fun {_ _} h' {w} hw ↦ by
    rw [Hom.vertices_mapArrowWalk, List.mem_map] at hw
    obtain ⟨x, hx, hxw⟩ := hw; exact hP'_avoid h' w (Subtype.ext hxw ▸ hx)
  refine ⟨Subtype.val_injective.comp hinj, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h; dsimp [P]; split_ifs with h'
    · rw [TauCeti.ArrowWalk.isPath_def, Hom.vertices_mapArrowWalk]
      exact ((TauCeti.ArrowWalk.isPath_def _).mp (hP'_path h')).map Subtype.val_injective
    · obtain ⟨rfl, rfl⟩ := (hcov h).resolve_left h'; exact hP₀_path
  · intro u v h; dsimp [P]; split_ifs with h'
    · exact Hom.length_mapArrowWalk ι (P' h') ▸ hP'_pos h'
    · obtain ⟨rfl, rfl⟩ := (hcov h).resolve_left h'; exact hP₀_pos
  · intro u v h w hw; dsimp [P] at hw; split_ifs at hw with h'
    · exact hA h' hw
    · obtain ⟨rfl, rfl⟩ := (hcov h).resolve_left h'
      exact (hP₀_avoid (b w).1 hw (b w).2).imp (hinj <| Subtype.ext ·) (hinj <| Subtype.ext ·)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    dsimp [P] at hz₁ hz₂; split_ifs at hz₁ with h₁' <;> split_ifs at hz₂ with h₂'
    · rw [Hom.vertices_mapArrowWalk, List.mem_map] at hz₁ hz₂
      obtain ⟨x₁, hx₁, rfl⟩ := hz₁; obtain ⟨x₂, hx₂, hx₂₁⟩ := hz₂
      have hx : x₂ = x₁ := Subtype.ext hx₂₁; subst hx
      obtain ⟨e1, e2⟩ := hP'_disj h₁' h₂' hne x₂ hx₁ hx₂
      exact ⟨e1.imp (congrArg Subtype.val) (congrArg Subtype.val),
        e2.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
    · obtain ⟨rfl, rfl⟩ := (hcov h₂).resolve_left h₂'
      rcases hP₀_avoid z hz₂ (hS h₁' hz₁) with rfl | rfl <;>
        exact ⟨(hA h₁' hz₁).imp (congrArg (Subtype.val ∘ b)) (congrArg (Subtype.val ∘ b)),
          by simp⟩
    · obtain ⟨rfl, rfl⟩ := (hcov h₁).resolve_left h₁'
      rcases hP₀_avoid z hz₁ (hS h₂' hz₂) with rfl | rfl <;>
        exact ⟨by simp,
          (hA h₂' hz₂).imp (congrArg (Subtype.val ∘ b)) (congrArg (Subtype.val ∘ b))⟩
    · obtain ⟨rfl, rfl⟩ := (hcov h₁).resolve_left h₁'
      obtain ⟨rfl, rfl⟩ := (hcov h₂).resolve_left h₂'; exact absurd rfl hne
  · intro u v h; dsimp [P]; split_ifs with h'
    · exact Hom.length_mapArrowWalk ι (P' h') ▸ hP'_mod h'
    · obtain ⟨rfl, rfl⟩ := (hcov h).resolve_left h'; exact hP₀_mod

end StructuralProperties
end Digraph

namespace SimpleGraph
section CongruenceTopologicalMinor
variable {U W V : Type*}

/-- An injective map `f : W → V` extends to a *congruence topological minor model* of `H` in `G`
with residues `r` and moduli `q` via positive-length simple paths `P h` satisfying
`((P h).length : ℤ) ≡ r ⟨s(u, v), _⟩ [ZMOD q ⟨s(u, v), _⟩]` for every edge `h : H.Adj u v`. -/
def IsCongruenceTopologicalMinorModel (H : SimpleGraph W) (G : SimpleGraph V)
    (r q : H.edgeSet → ℤ) (f : W → V) : Prop :=
  Function.Injective f ∧ ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
    (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
    (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
    (∀ ⦃u v : W⦄ (h : H.Adj u v), 0 < (P h).length) ∧
    (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ z ∈ (P h₁).support, z ∈ (P h₂).support → (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧
    ∀ ⦃u v : W⦄ (h : H.Adj u v), ((P h).length : ℤ) ≡ r ⟨s(u, v), H.mem_edgeSet.mpr h⟩
      [ZMOD q ⟨s(u, v), H.mem_edgeSet.mpr h⟩]

/-- Definitional unfolding of `SimpleGraph.IsCongruenceTopologicalMinorModel`. -/
theorem isCongruenceTopologicalMinorModel_def (H : SimpleGraph W) (G : SimpleGraph V)
    (r q : H.edgeSet → ℤ) (f : W → V) :
    H.IsCongruenceTopologicalMinorModel G r q f = (Function.Injective f ∧ ∃ P : ∀ ⦃u v : W⦄,
      H.Adj u v → G.Walk (f u) (f v), (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), 0 < (P h).length) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
        ∀ z ∈ (P h₁).support, z ∈ (P h₂).support →
          (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧ ∀ ⦃u v : W⦄ (h : H.Adj u v),
        ((P h).length : ℤ) ≡ r ⟨s(u, v), H.mem_edgeSet.mpr h⟩
          [ZMOD q ⟨s(u, v), H.mem_edgeSet.mpr h⟩]) := (rfl)

/-- Characterization of `SimpleGraph.IsCongruenceTopologicalMinorModel`. -/
@[simp, grind =] theorem isCongruenceTopologicalMinorModel_iff (H : SimpleGraph W)
    (G : SimpleGraph V) (r q : H.edgeSet → ℤ) (f : W → V) :
    H.IsCongruenceTopologicalMinorModel G r q f ↔ Function.Injective f ∧ ∃ P : ∀ ⦃u v : W⦄,
      H.Adj u v → G.Walk (f u) (f v), (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), 0 < (P h).length) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
        ∀ z ∈ (P h₁).support, z ∈ (P h₂).support →
          (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧ ∀ ⦃u v : W⦄ (h : H.Adj u v),
        ((P h).length : ℤ) ≡ r ⟨s(u, v), H.mem_edgeSet.mpr h⟩
          [ZMOD q ⟨s(u, v), H.mem_edgeSet.mpr h⟩] := .rfl

/-- `H.HasCongruenceTopologicalMinor G r q` holds when `G` contains a congruence topological
minor of `H`. -/
def HasCongruenceTopologicalMinor (H : SimpleGraph W) (G : SimpleGraph V)
    (r q : H.edgeSet → ℤ) : Prop := ∃ f : W → V, H.IsCongruenceTopologicalMinorModel G r q f

/-- Definitional unfolding of `SimpleGraph.HasCongruenceTopologicalMinor`. -/
theorem hasCongruenceTopologicalMinor_def (H : SimpleGraph W) (G : SimpleGraph V)
    (r q : H.edgeSet → ℤ) :
    H.HasCongruenceTopologicalMinor G r q =
      ∃ f : W → V, H.IsCongruenceTopologicalMinorModel G r q f := (rfl)

/-- Characterization of `SimpleGraph.HasCongruenceTopologicalMinor`. -/
@[simp, grind =] theorem hasCongruenceTopologicalMinor_iff (H : SimpleGraph W) (G : SimpleGraph V)
    (r q : H.edgeSet → ℤ) :
    H.HasCongruenceTopologicalMinor G r q ↔
      ∃ f : W → V, H.IsCongruenceTopologicalMinorModel G r q f := .rfl

/-- The branch-vertex map of a congruence topological minor model is injective. -/
theorem IsCongruenceTopologicalMinorModel.injective {H : SimpleGraph W} {G : SimpleGraph V}
    {r q : H.edgeSet → ℤ} {f : W → V} (hf : H.IsCongruenceTopologicalMinorModel G r q f) :
    Function.Injective f := hf.1

/-- Forgetting congruence constraints extracts `SimpleGraph.IsTopologicalMinorModel`. -/
theorem IsCongruenceTopologicalMinorModel.isTopologicalMinorModel {H : SimpleGraph W}
    {G : SimpleGraph V} {r q : H.edgeSet → ℤ} {f : W → V}
    (hf : H.IsCongruenceTopologicalMinorModel G r q f) : H.IsTopologicalMinorModel G f :=
  let ⟨hinj, P, hsymm, hpath, _, havoid, hdisj, _⟩ := hf; ⟨hinj, P, hsymm, hpath, havoid, hdisj⟩

/-- Forgetting congruence constraints yields a topological minor. -/
theorem HasCongruenceTopologicalMinor.isTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V}
    {r q : H.edgeSet → ℤ} (h : H.HasCongruenceTopologicalMinor G r q) :
    H.IsTopologicalMinor G := let ⟨f, hf⟩ := h; ⟨f, hf.isTopologicalMinorModel⟩

/-- Any topological minor model satisfies arbitrary congruence constraints modulo `1`. -/
theorem IsTopologicalMinorModel.isCongruenceTopologicalMinorModel_one {H : SimpleGraph W}
    {G : SimpleGraph V} {f : W → V} (hf : H.IsTopologicalMinorModel G f) (r : H.edgeSet → ℤ) :
    H.IsCongruenceTopologicalMinorModel G r (fun _ ↦ 1) f := by
  rcases hf with ⟨hinj, P, hsymm, hpath, havoid, hdisj⟩
  refine ⟨hinj, P, hsymm, hpath, fun _ _ h ↦ ?_, havoid, hdisj, fun _ _ _ ↦ Int.modEq_one⟩
  exact Nat.pos_of_ne_zero fun h0 ↦ hinj.ne h.ne (Walk.eq_of_length_eq_zero h0)

/-- Any topological minor admits a congruence topological minor realization modulo `1`. -/
theorem IsTopologicalMinor.hasCongruenceTopologicalMinor_one {H : SimpleGraph W}
    {G : SimpleGraph V} (h : H.IsTopologicalMinor G) (r : H.edgeSet → ℤ) :
    H.HasCongruenceTopologicalMinor G r (fun _ ↦ 1) :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isCongruenceTopologicalMinorModel_one r⟩

/-- Topological minor containment equals congruence topological minor containment modulo `1`. -/
theorem isTopologicalMinor_iff_hasCongruenceTopologicalMinor_one {H : SimpleGraph W}
    {G : SimpleGraph V} (r : H.edgeSet → ℤ) :
    H.IsTopologicalMinor G ↔ H.HasCongruenceTopologicalMinor G r (fun _ ↦ 1) :=
  ⟨fun h ↦ h.hasCongruenceTopologicalMinor_one r, fun h ↦ h.isTopologicalMinor⟩

/-- Constructor for `SimpleGraph.IsCongruenceTopologicalMinorModel` canonically symmetrizing an
arbitrary directed assignment of internally disjoint simple paths satisfying the edge congruences.
-/
theorem IsCongruenceTopologicalMinorModel.of_unsymmetrized {H : SimpleGraph W}
    {G : SimpleGraph V} {r q : H.edgeSet → ℤ} {f : W → V} (hf : Function.Injective f)
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    (havoid : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z ∈ (P h₁).support, z ∈ (P h₂).support →
        (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂))
    (hmod : ∀ ⦃u v : W⦄ (h : H.Adj u v), ((P h).length : ℤ) ≡
      r ⟨s(u, v), H.mem_edgeSet.mpr h⟩ [ZMOD q ⟨s(u, v), H.mem_edgeSet.mpr h⟩]) :
    H.IsCongruenceTopologicalMinorModel G r q f := by
  classical
  let Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v) := fun u v h ↦
    if (Quot.out s(u, v)).1 = u then P h else (P h.symm).reverse
  have hQ_or : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h = P h ∨ Q h = (P h.symm).reverse :=
    fun u v h ↦ by dsimp [Q]; split_ifs <;> simp
  have hQ_supp : ∀ {u v : W} (h : H.Adj u v) {z : V}, z ∈ (Q h).support →
      ∃ (x y : W) (hxy : H.Adj x y), s(x, y) = s(u, v) ∧ z ∈ (P hxy).support ∧
        (z = f x ∨ z = f y → z = f u ∨ z = f v) := fun {u v} h {z} hz ↦ by
    rcases hQ_or h with hQ | hQ
    · exact ⟨u, v, h, rfl, hQ ▸ hz, id⟩
    · rw [hQ, Walk.support_reverse, List.mem_reverse] at hz
      exact ⟨v, u, h.symm, Sym2.eq_swap, hz, Or.symm⟩
  refine ⟨hf, Q, ?_, ?_,
    fun _ _ h ↦ Nat.pos_of_ne_zero fun h0 ↦ hf.ne h.ne (Walk.eq_of_length_eq_zero h0),
    ?_, ?_, ?_⟩
  · intro u v h; dsimp [Q]; rw [Sym2.eq_swap]; split_ifs with h1 h2 h3
    exacts [absurd (h2.symm.trans h1) h.ne, (Walk.reverse_reverse _).symm, rfl,
      absurd (Sym2.mem_iff.mp (Sym2.out_fst_mem s(u, v))) (not_or.mpr ⟨h3, h1⟩)]
  · intro u v h; rcases hQ_or h with hQ | hQ; exacts [hQ ▸ hpath h, hQ ▸ (hpath h.symm).reverse]
  · intro u v h w hw; rcases hQ_or h with hQ | hQ
    · exact havoid h w (hQ ▸ hw)
    · rw [hQ, Walk.support_reverse, List.mem_reverse] at hw; exact (havoid h.symm w hw).symm
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    obtain ⟨x₁, y₁, hxy₁, hs₁, hv₁, hend₁⟩ := hQ_supp h₁ hz₁
    obtain ⟨x₂, y₂, hxy₂, hs₂, hv₂, hend₂⟩ := hQ_supp h₂ hz₂
    obtain ⟨hd₁, hd₂⟩ :=
      hdisj hxy₁ hxy₂ (fun heq ↦ hne (hs₁.symm.trans (heq.trans hs₂))) z hv₁ hv₂
    exact ⟨hend₁ hd₁, hend₂ hd₂⟩
  · intro u v h; rcases hQ_or h with hQ | hQ
    · exact hQ ▸ hmod h
    · rw [hQ, Walk.length_reverse]
      have hedge : (⟨s(v, u), H.mem_edgeSet.mpr h.symm⟩ : H.edgeSet) =
          ⟨s(u, v), H.mem_edgeSet.mpr h⟩ := Subtype.ext Sym2.eq_swap
      simpa [hedge] using hmod h.symm

end CongruenceTopologicalMinor
end SimpleGraph

namespace Digraph
section OrientationBridge
variable {W V : Type*}

private def arrowWalkToWalk {G : SimpleGraph V} {x : V} :
    ∀ {y : V}, TauCeti.ArrowWalk G.toDigraph.AdjHom x y → G.Walk x y
  | _, @Quiver.Path.nil _ .(_) _ => SimpleGraph.Walk.nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    (arrowWalkToWalk p).concat ((SimpleGraph.toDigraph_adj G _ _).mp e.down)

private lemma length_arrowWalkToWalk {G : SimpleGraph V} {x y : V}
    (p : TauCeti.ArrowWalk G.toDigraph.AdjHom x y) : (arrowWalkToWalk p).length = p.length := by
  induction p with | nil => rfl | @cons _ _ q _ ih =>
    change ((arrowWalkToWalk q).concat _).length = TauCeti.ArrowWalk.length q + 1
    rw [SimpleGraph.Walk.length_concat, ih]

private lemma support_arrowWalkToWalk {G : SimpleGraph V} {x y : V}
    (p : TauCeti.ArrowWalk G.toDigraph.AdjHom x y) :
    (arrowWalkToWalk p).support = p.vertices := by
  induction p with | nil => rfl | @cons _ _ q e ih =>
    change ((arrowWalkToWalk q).concat _).support = (TauCeti.ArrowWalk.cons q e).vertices
    rw [SimpleGraph.Walk.support_concat, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append]

private lemma isPath_arrowWalkToWalk {G : SimpleGraph V} {x y : V}
    {p : TauCeti.ArrowWalk G.toDigraph.AdjHom x y} (hp : p.IsPath) : (arrowWalkToWalk p).IsPath :=
  (SimpleGraph.Walk.isPath_def _).mpr <|
    support_arrowWalkToWalk p ▸ (TauCeti.ArrowWalk.isPath_def _).mp hp

/-- **Orientation-to-bidirected congruence bridge (model form)**: if `D_F` is an orientation of a
simple graph `F` and `b` is a directed congruence subdivision model of `D_F` in `G.toDigraph` for
the pullbacks of `r, q : F.edgeSet → ℤ` along `D_F.Adj u v → F.Adj u v`, then `b` extends to a
congruence topological minor model of `F` in `G` with residues `r` and moduli `q`. -/
theorem IsOrientationOf.simpleGraph_isCongruenceTopologicalMinorModel {F : SimpleGraph W}
    {G : SimpleGraph V} {D_F : Digraph W} (hDF : D_F.IsOrientationOf F)
    {r q : F.edgeSet → ℤ} {b : W → V}
    (hb : D_F.IsCongruenceSubdivisionModel G.toDigraph
      (fun e ↦ r ⟨s(e.1.1, e.1.2), F.mem_edgeSet.mpr (hDF.adj_of_adj e.2)⟩)
      (fun e ↦ q ⟨s(e.1.1, e.1.2), F.mem_edgeSet.mpr (hDF.adj_of_adj e.2)⟩) b) :
    F.IsCongruenceTopologicalMinorModel G r q b := by
  classical
  rcases hb with ⟨hinj, P, hpath, _, havoid, hdisj, hmod⟩
  let Q : ∀ ⦃u v : W⦄, F.Adj u v → G.Walk (b u) (b v) := fun u v h ↦
    if huv : D_F.Adj u v then arrowWalkToWalk (P huv)
    else (arrowWalkToWalk (P ((hDF.adj_or_adj_of_adj h).resolve_left huv))).reverse
  have hQ_supp : ∀ {u v : W} (h : F.Adj u v) {z : V}, z ∈ (Q h).support →
      ∃ (x y : W) (hxy : D_F.Adj x y), s(x, y) = s(u, v) ∧ z ∈ (P hxy).vertices ∧
        (z = b x ∨ z = b y → z = b u ∨ z = b v) := fun {u v} h {z} hz ↦ by
    dsimp [Q] at hz; split_ifs at hz with huv
    · exact ⟨u, v, huv, rfl, support_arrowWalkToWalk (P huv) ▸ hz, id⟩
    · have hvu := (hDF.adj_or_adj_of_adj h).resolve_left huv
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, support_arrowWalkToWalk] at hz
      exact ⟨v, u, hvu, Sym2.eq_swap, hz, Or.symm⟩
  refine SimpleGraph.IsCongruenceTopologicalMinorModel.of_unsymmetrized hinj Q ?_ ?_ ?_ ?_
  · intro u v h; dsimp [Q]; split_ifs with huv; exacts [isPath_arrowWalkToWalk (hpath huv),
      (isPath_arrowWalkToWalk (hpath ((hDF.adj_or_adj_of_adj h).resolve_left huv))).reverse]
  · intro u v h w hw; dsimp [Q] at hw; split_ifs at hw with huv
    · exact havoid huv w (support_arrowWalkToWalk (P huv) ▸ hw)
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, support_arrowWalkToWalk] at hw
      exact (havoid ((hDF.adj_or_adj_of_adj h).resolve_left huv) w hw).symm
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    obtain ⟨x₁, y₁, hxy₁, hs₁, hv₁, hend₁⟩ := hQ_supp h₁ hz₁
    obtain ⟨x₂, y₂, hxy₂, hs₂, hv₂, hend₂⟩ := hQ_supp h₂ hz₂
    obtain ⟨hd₁, hd₂⟩ := hdisj hxy₁ hxy₂ (fun heq ↦ hne (by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact hs₁.symm.trans hs₂)) z hv₁ hv₂
    exact ⟨hend₁ hd₁, hend₂ hd₂⟩
  · intro u v h; dsimp [Q]; split_ifs with huv
    · exact length_arrowWalkToWalk (P huv) ▸ hmod huv
    · rw [SimpleGraph.Walk.length_reverse, length_arrowWalkToWalk]
      have hedge : (⟨s(v, u), F.mem_edgeSet.mpr
          (hDF.adj_of_adj ((hDF.adj_or_adj_of_adj h).resolve_left huv))⟩ : F.edgeSet) =
          ⟨s(u, v), F.mem_edgeSet.mpr h⟩ := Subtype.ext Sym2.eq_swap
      simpa [hedge] using hmod ((hDF.adj_or_adj_of_adj h).resolve_left huv)

/-- **Orientation-to-bidirected congruence bridge (existence form)**: if `D_F` is an orientation
of `F` admitting a congruence subdivision in `G.toDigraph` for the pulled-back congruences, then
`F` is a congruence topological minor of `G` with residues `r` and moduli `q`. -/
theorem IsOrientationOf.simpleGraph_hasCongruenceTopologicalMinor {F : SimpleGraph W}
    {G : SimpleGraph V} {D_F : Digraph W} (hDF : D_F.IsOrientationOf F) {r q : F.edgeSet → ℤ}
    (h : D_F.HasCongruenceSubdivision G.toDigraph
      (fun e ↦ r ⟨s(e.1.1, e.1.2), F.mem_edgeSet.mpr (hDF.adj_of_adj e.2)⟩)
      (fun e ↦ q ⟨s(e.1.1, e.1.2), F.mem_edgeSet.mpr (hDF.adj_of_adj e.2)⟩)) :
    F.HasCongruenceTopologicalMinor G r q :=
  let ⟨b, hb⟩ := h; ⟨b, hDF.simpleGraph_isCongruenceTopologicalMinorModel hb⟩

end OrientationBridge

section Witnesses

/-- Positive congruence-subdivision witness: `directedCycle 2` embeds as a congruence subdivision
into `directedCycle 3` with path length `1 ≡ 1 [ZMOD 2]` on `(0, 1)` and `2 ≡ 0 [ZMOD 2]` on
`(1, 0)`. -/
theorem hasCongruenceSubdivision_directedCycle_two_three :
    (directedCycle 2).HasCongruenceSubdivision (directedCycle 3)
      (fun e ↦ if e.1 = (0, 1) then 1 else 0) (fun _ ↦ 2) := by
  let b : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 1
  have hadj : ∀ {u v : Fin 2}, (directedCycle 2).Adj u v → (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) :=
    fun {u v} h ↦ by rw [directedCycle_adj] at h; fin_cases u <;> fin_cases v <;> simp_all
  let p01 : TauCeti.ArrowWalk (directedCycle 3).AdjHom 0 1 :=
    (TauCeti.ArrowWalk.nil 0).cons ⟨(directedCycle_adj 0 1).mpr (by decide)⟩
  let p10 : TauCeti.ArrowWalk (directedCycle 3).AdjHom 1 0 :=
    ((TauCeti.ArrowWalk.nil 1).cons ⟨(directedCycle_adj 1 2).mpr (by decide)⟩).cons
      ⟨(directedCycle_adj 2 0).mpr (by decide)⟩
  let P : ∀ ⦃u v : Fin 2⦄, (directedCycle 2).Adj u v →
      TauCeti.ArrowWalk (directedCycle 3).AdjHom (b u) (b v) := fun u v h ↦
    if h01 : u = 0 ∧ v = 1 then h01.1 ▸ h01.2 ▸ p01
    else have h10 : u = 1 ∧ v = 0 := (hadj h).resolve_left h01; h10.1 ▸ h10.2 ▸ p10
  refine ⟨b, fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all [b], P,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h; rcases hadj h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [P, p01, p10, b, TauCeti.ArrowWalk.isPath_def]
  · intro u v h; rcases hadj h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P, p01, p10]
  · intro u v h w hw; rcases hadj h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (fin_cases w <;> simp_all [P, p01, p10, b])
  · intro u₁ v₁ u₂ v₂ h₁ h₂ _ z hz₁ hz₂
    rcases hadj h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hadj h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [P, p01, p10, b, or_comm]
  · intro u v h; rcases hadj h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P, p01, p10, Int.ModEq.refl]

/-- Negative witness: `directedCycle 2` admits no directed subdivision in `(⊥ : Digraph (Fin 3))`.
-/
theorem not_containsSubdivision_directedCycle_two_bot_fin3 :
    ¬ (directedCycle 2).ContainsSubdivision (⊥ : Digraph (Fin 3)) := by
  rintro ⟨b, _, P, _, hpos, _⟩
  exact Nat.lt_irrefl 0
    (arrowWalk_bot_length_zero (P ((directedCycle_adj 0 1).mpr (by decide))) ▸ hpos _)

end Witnesses
end Digraph

namespace SimpleGraph

/-- If every orientation `D_F` of `F` admits a congruence subdivision in `G.toDigraph` for the
pulled-back congruence parameters, then `F` is a congruence topological minor of `G` (via
`SimpleGraph.exists_isOrientationOf`). -/
theorem hasCongruenceTopologicalMinor_of_forall_isOrientationOf {W V : Type*} {F : SimpleGraph W}
    {G : SimpleGraph V} {r q : F.edgeSet → ℤ}
    (h : ∀ D_F : Digraph W, (hDF : D_F.IsOrientationOf F) →
      D_F.HasCongruenceSubdivision G.toDigraph
        (fun e ↦ r ⟨s(e.1.1, e.1.2), F.mem_edgeSet.mpr (hDF.adj_of_adj e.2)⟩)
        (fun e ↦ q ⟨s(e.1.1, e.1.2), F.mem_edgeSet.mpr (hDF.adj_of_adj e.2)⟩)) :
    F.HasCongruenceTopologicalMinor G r q :=
  let ⟨D_F, hDF⟩ := F.exists_isOrientationOf
  hDF.simpleGraph_hasCongruenceTopologicalMinor (h D_F hDF)

section Witnesses

private lemma walk_bot_eq {V : Type*} {x y : V} (p : (⊥ : SimpleGraph V).Walk x y) : x = y := by
  cases p with | nil => rfl | cons h _ => exact h.elim

/-- Positive undirected congruence-topological-minor witness: `completeGraph (Fin 2)` embeds into
`completeGraph (Fin 3)` with edge path length `2 ≡ 0 [ZMOD 2]`. -/
theorem hasCongruenceTopologicalMinor_completeGraph_fin2_fin3 :
    (completeGraph (Fin 2)).HasCongruenceTopologicalMinor (completeGraph (Fin 3))
      (fun _ ↦ 0) (fun _ ↦ 2) := by
  let f : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 1
  have hadj : ∀ {u v : Fin 2}, (completeGraph (Fin 2)).Adj u v →
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) :=
    fun {u v} h ↦ by fin_cases u <;> fin_cases v <;> simp_all [completeGraph_eq_top]
  let P : ∀ ⦃u v : Fin 2⦄, (completeGraph (Fin 2)).Adj u v →
      (completeGraph (Fin 3)).Walk (f u) (f v) := fun u v _ ↦
    Walk.cons (show (completeGraph (Fin 3)).Adj (f u) 2 by fin_cases u <;> decide)
      (Walk.cons (show (completeGraph (Fin 3)).Adj 2 (f v) by fin_cases v <;> decide) Walk.nil)
  refine ⟨f, IsCongruenceTopologicalMinorModel.of_unsymmetrized
      (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all [f]) P ?_ ?_ ?_
      (fun _ _ _ ↦ by simp only [P, Walk.length_cons, Walk.length_nil]; decide)⟩
  · intro u v h; rcases hadj h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P, Walk.isPath_def, f]
  · intro u v h w hw
    rcases hadj h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases w <;> simp_all [P, f])
  · intro u₁ v₁ u₂ v₂ h₁ h₂ _ z hz₁ hz₂
    rcases hadj h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hadj h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [P, f, Sym2.eq_swap]

/-- Negative undirected witness: `completeGraph (Fin 2)` is not a congruence topological minor of
`(⊥ : SimpleGraph (Fin 3))` for any congruence parameters. -/
theorem not_hasCongruenceTopologicalMinor_completeGraph_fin2_bot_fin3
    (r q : (completeGraph (Fin 2)).edgeSet → ℤ) :
    ¬ (completeGraph (Fin 2)).HasCongruenceTopologicalMinor (⊥ : SimpleGraph (Fin 3)) r q := by
  rintro ⟨f, hf⟩; obtain ⟨hinj, P, _⟩ := hf.isTopologicalMinorModel
  exact hinj.ne (by decide) (walk_bot_eq (P (show (completeGraph (Fin 2)).Adj 0 1 by decide)))

end Witnesses
end SimpleGraph
