module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Twin
public import PaperLib.Combinatorics.Digraph.WeaklySymmetric
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Bipartite Digraphs, Color-Preserving Automorphisms, and Index-2 Dichotomy

This module develops bipartite partitions `Digraph.IsBipartiteWith` on arbitrary vertex types,
bridges them to `SimpleGraph.IsBipartiteWith`, `SimpleGraph.Coloring`, `IsCompl`, `SimpleGraph.Iso`,
`MulAction.stabilizer`, and `Digraph.Iso.toPermHom`, proves the connected index-2 dichotomy
(`Digraph.colorPreserving_or_colorSwitching_of_connected`,
`Digraph.IsBipartiteWith.index_colorPreservingAut_le_two`), constructs the disconnected component
automorphism product `Digraph.disjointUnionAutHom`, and provides `Fin 2` / `Fin 3` separation
witnesses.

### Boundary regimes (`\label{rem:digraph_bipartite_boundary}`)
Self-loops are excluded (`IsBipartiteWith.isLoopless`), so bridging `D.IsBipartiteWith U W` to
`D.toSimpleGraphInclusive.IsBipartiteWith U W` requires `D.IsLoopless` alongside `IsCompl U W`
(equivalently `U ∪ W = Set.univ`). On `V`, `D.toSimpleGraphInclusive.Connected` supplies
`[Nonempty V]`.

## Main declarations

- `Digraph.IsBipartiteWith`, `Digraph.isBipartiteWith_def`, `Digraph.isBipartiteWith_iff`,
  `Digraph.IsBipartiteWith.{symm, isLoopless, isCompl, induce, mono, toSimpleGraphInclusive,
  isBipartite, toColoring}`, `Digraph.isBipartiteWith_comm`, `Digraph.Iso.isBipartiteWith_iff`,
  `Digraph.isBipartiteWith_iff_toSimpleGraphInclusive`,
  `Digraph.isBipartiteWith_iff_toSimpleGraphInclusive_union`, `Digraph.isBipartiteWith_of_coloring`,
  `Digraph.isBipartite_iff_exists_isBipartiteWith`, `SimpleGraph.IsBipartiteWith.toDigraph`,
  `SimpleGraph.IsBipartiteWith.toDigraph_of_isCompl`, `SimpleGraph.isBipartiteWith_toDigraph_iff`,
  `Digraph.Iso.toSimpleGraphInclusiveHom`
- `Digraph.colorPreservingAut`, `Digraph.mem_colorPreservingAut_iff`,
  `Digraph.colorPreservingAut_eq_comap_stabilizer`, `Digraph.mem_colorPreservingAut_iff_stabilizer`,
  `Digraph.colorPreservingAut_le_comap_toSimpleGraphInclusive`, `Digraph.IsColorSwitching`,
  `Digraph.IsColorSwitching.toSimpleGraphInclusive`, `Digraph.isColorSwitching_iff_toPermHom`,
  `Digraph.IsBipartiteWith.{mem_colorPreservingAut_iff_right, mem_colorPreservingAut_iff_and}`
- `Digraph.colorPreserving_or_colorSwitching_of_connected`,
  `Digraph.IsBipartiteWith.{colorSwitchHom, colorSwitchHom_eq_swap_iff,
  quotientColorPreservingAutEquivRange, normal_colorPreservingAut,
  index_colorPreservingAut_le_two}`
- `Digraph.disjointUnionAutHom`, `Digraph.injective_disjointUnionAutHom`,
  `Digraph.toPermHom_comp_disjointUnionAutHom`
- `Digraph.botEquivPerm`, `Digraph.botEquivPerm_toMonoidHom`, `Digraph.symmEdgeFinTwo`,
  `Digraph.dirEdgeFinTwo`, `Digraph.index_colorPreservingAut_{symmEdgeFinTwo, dirEdgeFinTwo}`,
  `Digraph.two_lt_index_colorPreservingAut_bot_finThree`
-/

@[expose] public section

open Function
open scoped Pointwise

namespace Digraph

/-! ### 1. Bipartite Partitions of Digraphs -/

section IsBipartiteWith
variable {V : Type*}

/-- A digraph `D` on `V` is bipartite with respect to parts `U` and `W` if `U` and `W` are
disjoint, cover `Set.univ`, and every arc of `D` joins a vertex in `U` with a vertex in `W`. -/
structure IsBipartiteWith (D : Digraph V) (U W : Set V) : Prop where
  /-- The two vertex parts `U` and `W` are disjoint. -/
  disjoint : Disjoint U W
  /-- The two vertex parts `U` and `W` cover the entire vertex type `V`. -/
  union_eq : U ∪ W = Set.univ
  /-- Every directed arc has one endpoint in `U` and the other in `W`. -/
  mem_of_adj : ∀ ⦃u v : V⦄, D.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)

/-- Propositional unfolding of `Digraph.IsBipartiteWith`. -/
lemma isBipartiteWith_def (D : Digraph V) (U W : Set V) :
    D.IsBipartiteWith U W =
      (Disjoint U W ∧ U ∪ W = Set.univ ∧
        ∀ ⦃u v : V⦄, D.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) :=
  propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

@[grind =] theorem isBipartiteWith_iff {D : Digraph V} {U W : Set V} :
    D.IsBipartiteWith U W ↔
      Disjoint U W ∧ U ∪ W = Set.univ ∧
        ∀ ⦃u v : V⦄, D.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsBipartiteWith
variable {D D₁ D₂ : Digraph V} {U W : Set V}

/-- Swapping the two parts of a bipartite partition yields a bipartite partition. -/
theorem symm (h : D.IsBipartiteWith U W) : D.IsBipartiteWith W U where
  disjoint := h.disjoint.symm
  union_eq := (Set.union_comm W U).trans h.union_eq
  mem_of_adj _ _ hadj := (h.mem_of_adj hadj).symm

/-- Every bipartite digraph is loopless. -/
theorem isLoopless (h : D.IsBipartiteWith U W) : D.IsLoopless := fun _ hv ↦ by
  rcases h.mem_of_adj hv with ⟨hu, hw⟩ | ⟨hw, hu⟩ <;> exact Set.disjoint_left.mp h.disjoint hu hw

/-- The two parts `(U, W)` of a bipartite digraph are Boolean complements in `Set V`. -/
theorem isCompl (h : D.IsBipartiteWith U W) : IsCompl U W :=
  isCompl_iff.mpr ⟨h.disjoint, codisjoint_iff.mpr h.union_eq⟩

/-- Every vertex belongs to either `U` or `W`. -/
theorem mem_or_mem (h : D.IsBipartiteWith U W) (v : V) : v ∈ U ∨ v ∈ W := by
  have hv : v ∈ U ∪ W := h.union_eq.symm ▸ Set.mem_univ v; exact hv

/-- A vertex in `U` does not belong to `W`. -/
theorem not_mem_right_of_mem_left (h : D.IsBipartiteWith U W) {v : V} (hv : v ∈ U) : v ∉ W :=
  Set.disjoint_left.mp h.disjoint hv

/-- A vertex in `W` does not belong to `U`. -/
theorem not_mem_left_of_mem_right (h : D.IsBipartiteWith U W) {v : V} (hv : v ∈ W) : v ∉ U :=
  Set.disjoint_right.mp h.disjoint hv

theorem mem_left_iff_not_mem_right (h : D.IsBipartiteWith U W) {v : V} : v ∈ U ↔ v ∉ W :=
  ⟨h.not_mem_right_of_mem_left, fun hnw ↦ (h.mem_or_mem v).resolve_right hnw⟩

theorem mem_right_iff_not_mem_left (h : D.IsBipartiteWith U W) {v : V} : v ∈ W ↔ v ∉ U :=
  h.symm.mem_left_iff_not_mem_right

/-- In a bipartite partition `(U, W)`, `Uᶜ = W`. -/
theorem compl_left_eq_right (h : D.IsBipartiteWith U W) : Uᶜ = W := by
  ext v; exact h.mem_right_iff_not_mem_left.symm

/-- In a bipartite partition `(U, W)`, `Wᶜ = U`. -/
theorem compl_right_eq_left (h : D.IsBipartiteWith U W) : Wᶜ = U := h.symm.compl_left_eq_right

/-- If `D.Adj u v` and `u ∈ U`, then `v ∈ W`. -/
theorem mem_right_of_adj_left (h : D.IsBipartiteWith U W) {u v : V} (hadj : D.Adj u v)
    (hu : u ∈ U) : v ∈ W :=
  (h.mem_of_adj hadj).elim And.right fun ⟨huW, _⟩ ↦ (h.not_mem_right_of_mem_left hu huW).elim

/-- If `D.Adj u v` and `u ∈ W`, then `v ∈ U`. -/
theorem mem_left_of_adj_right (h : D.IsBipartiteWith U W) {u v : V} (hadj : D.Adj u v)
    (hu : u ∈ W) : v ∈ U := h.symm.mem_right_of_adj_left hadj hu

/-- If `D.Adj u v` and `v ∈ U`, then `u ∈ W`. -/
theorem mem_right_of_adj_left' (h : D.IsBipartiteWith U W) {u v : V} (hadj : D.Adj u v)
    (hv : v ∈ U) : u ∈ W :=
  (h.mem_of_adj hadj).elim (fun ⟨_, hvW⟩ ↦ (h.not_mem_right_of_mem_left hv hvW).elim) And.left

/-- If `D.Adj u v` and `v ∈ W`, then `u ∈ U`. -/
theorem mem_left_of_adj_right' (h : D.IsBipartiteWith U W) {u v : V} (hadj : D.Adj u v)
    (hv : v ∈ W) : u ∈ U := h.symm.mem_right_of_adj_left' hadj hv

/-- No arc of `D` joins two vertices in `U`. -/
theorem not_adj_of_mem_left (h : D.IsBipartiteWith U W) {u v : V} (hu : u ∈ U) (hv : v ∈ U) :
    ¬ D.Adj u v := fun hadj ↦ h.not_mem_right_of_mem_left hv (h.mem_right_of_adj_left hadj hu)

/-- No arc of `D` joins two vertices in `W`. -/
theorem not_adj_of_mem_right (h : D.IsBipartiteWith U W) {u v : V} (hu : u ∈ W) (hv : v ∈ W) :
    ¬ D.Adj u v := h.symm.not_adj_of_mem_left hu hv

/-- Restricting a bipartite digraph to `S` yields a bipartite induced subdigraph. -/
theorem induce (h : D.IsBipartiteWith U W) (S : Set V) :
    (D.induce S).IsBipartiteWith (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' W) where
  disjoint := Set.disjoint_left.mpr fun _ hxU hxW ↦ h.not_mem_right_of_mem_left hxU hxW
  union_eq := by ext x; simpa using h.mem_or_mem x.1
  mem_of_adj _ _ hadj := h.mem_of_adj (induce_adj.mp hadj)

/-- Bipartiteness with fixed parts `(U, W)` is downward closed under `D₁ ≤ D₂`. -/
theorem mono (h : D₂.IsBipartiteWith U W) (hle : D₁ ≤ D₂) : D₁.IsBipartiteWith U W :=
  ⟨h.disjoint, h.union_eq, fun _ _ hadj ↦ h.mem_of_adj (hle hadj)⟩

/-- Reversing all arcs of a bipartite digraph preserves its bipartition `(U, W)`. -/
theorem reverse (h : D.IsBipartiteWith U W) : D.reverse.IsBipartiteWith U W :=
  ⟨h.disjoint, h.union_eq,
    fun _ _ hadj ↦ ((h.mem_of_adj (reverse_adj.mp hadj)).symm).imp And.symm And.symm⟩

/-- The inclusive underlying simple graph satisfies `SimpleGraph.IsBipartiteWith U W`. -/
theorem toSimpleGraphInclusive (h : D.IsBipartiteWith U W) :
    D.toSimpleGraphInclusive.IsBipartiteWith U W where
  disjoint := h.disjoint
  mem_of_adj _ _ hadj := by
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
    exact hadj.2.elim (fun huv ↦ h.mem_of_adj huv)
      fun hvu ↦ ((h.mem_of_adj hvu).symm).imp And.symm And.symm

/-- The inclusive underlying simple graph of a bipartite digraph is `2`-colorable. -/
theorem isBipartite (h : D.IsBipartiteWith U W) : D.toSimpleGraphInclusive.IsBipartite :=
  h.toSimpleGraphInclusive.isBipartite

/-- Canonical `Bool`-coloring of `D.toSimpleGraphInclusive` induced by `D.IsBipartiteWith U W`. -/
def toColoring (h : D.IsBipartiteWith U W) [DecidablePred (· ∈ U)] :
    D.toSimpleGraphInclusive.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v ↦ decide (v ∈ U)) fun {u v} hadj ↦ by
    rcases h.toSimpleGraphInclusive.mem_of_adj hadj with ⟨hu, hvW⟩ | ⟨huW, hv⟩
    · simp [hu, h.not_mem_left_of_mem_right hvW]
    · simp [hv, h.not_mem_left_of_mem_right huW]

/-- Evaluation of `IsBipartiteWith.toColoring` at a vertex `v`. -/
@[simp] theorem toColoring_apply (h : D.IsBipartiteWith U W) [DecidablePred (· ∈ U)] (v : V) :
    h.toColoring v = decide (v ∈ U) := rfl

end IsBipartiteWith

/-- Bipartiteness is symmetric in the two vertex parts. -/
theorem isBipartiteWith_comm {D : Digraph V} {U W : Set V} :
    D.IsBipartiteWith U W ↔ D.IsBipartiteWith W U := ⟨IsBipartiteWith.symm, IsBipartiteWith.symm⟩

@[simp] theorem isBipartiteWith_reverse_iff {D : Digraph V} {U W : Set V} :
    D.reverse.IsBipartiteWith U W ↔ D.IsBipartiteWith U W :=
  ⟨fun h ↦ by simpa [reverse_reverse] using h.reverse, IsBipartiteWith.reverse⟩

/-- Characterization of `D.IsBipartiteWith U W` via looplessness, `SimpleGraph.IsBipartiteWith`,
and `IsCompl U W`. -/
theorem isBipartiteWith_iff_toSimpleGraphInclusive {D : Digraph V} {U W : Set V} :
    D.IsBipartiteWith U W ↔
      D.IsLoopless ∧ D.toSimpleGraphInclusive.IsBipartiteWith U W ∧ IsCompl U W := by
  refine ⟨fun h ↦ ⟨h.isLoopless, h.toSimpleGraphInclusive, h.isCompl⟩,
    fun ⟨hloop, hG, hc⟩ ↦ ⟨hG.disjoint, codisjoint_iff.mp hc.codisjoint, fun u v hadj ↦ ?_⟩⟩
  exact hG.mem_of_adj ⟨hloop.ne_of_adj hadj, .inl hadj⟩

/-- Characterization of `D.IsBipartiteWith U W` via looplessness, `SimpleGraph.IsBipartiteWith`,
and `U ∪ W = Set.univ`. -/
theorem isBipartiteWith_iff_toSimpleGraphInclusive_union {D : Digraph V} {U W : Set V} :
    D.IsBipartiteWith U W ↔
      D.IsLoopless ∧ D.toSimpleGraphInclusive.IsBipartiteWith U W ∧ U ∪ W = Set.univ := by
  rw [isBipartiteWith_iff_toSimpleGraphInclusive]
  exact ⟨fun ⟨h1, h2, hc⟩ ↦ ⟨h1, h2, codisjoint_iff.mp hc.codisjoint⟩,
    fun ⟨h1, h2, hcov⟩ ↦ ⟨h1, h2, isCompl_iff.mpr ⟨h2.disjoint, codisjoint_iff.mpr hcov⟩⟩⟩

/-- A `Bool`-coloring of `D.toSimpleGraphInclusive` on a loopless digraph `D` induces a bipartite
partition `({v | C v = true}, {v | C v = false})`. -/
theorem isBipartiteWith_of_coloring {D : Digraph V} (hloop : D.IsLoopless)
    (C : D.toSimpleGraphInclusive.Coloring Bool) :
    D.IsBipartiteWith {v | C v = true} {v | C v = false} where
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp_all
  union_eq := Set.ext fun v ↦ by cases hcv : C v <;> simp [hcv]
  mem_of_adj u v hadj := by
    have hne : C u ≠ C v := C.valid ⟨hloop.ne_of_adj hadj, .inl hadj⟩
    cases hcu : C u <;> cases hcv : C v <;> simp_all

/-- A digraph admits a bipartite partition `(U, W)` if and only if it is loopless and its inclusive
underlying simple graph is `2`-colorable. -/
theorem isBipartite_iff_exists_isBipartiteWith {D : Digraph V} :
    (D.IsLoopless ∧ D.toSimpleGraphInclusive.IsBipartite) ↔
      ∃ U W : Set V, D.IsBipartiteWith U W := by
  refine ⟨fun ⟨hloop, hbip⟩ ↦ ?_, fun ⟨_, _, h⟩ ↦ ⟨h.isLoopless, h.isBipartite⟩⟩
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  refine ⟨s, sᶜ, isBipartiteWith_iff_toSimpleGraphInclusive.mpr ⟨hloop, ?_, isCompl_compl⟩⟩
  refine ⟨disjoint_compl_right, fun {u v} hadj ↦ ?_⟩
  rcases hst.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
  exacts [.inl ⟨hu, hst.disjoint.subset_compl_left hv⟩, .inr ⟨hst.disjoint.subset_compl_left hu,
    hv⟩]

/-- `Digraph.completeBipartiteGraph U W` is bipartite with respect to the summand ranges. -/
theorem isBipartiteWith_completeBipartiteGraph (U W : Type*) :
    (completeBipartiteGraph U W).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr (by rintro _ ⟨u, rfl⟩ ⟨w, h⟩; exact Sum.inl_ne_inr h.symm)
  union_eq := by ext (u | w) <;> simp
  mem_of_adj
    | .inl u, .inr w, _ => .inl ⟨⟨u, rfl⟩, ⟨w, rfl⟩⟩
    | .inr w, .inl u, _ => .inr ⟨⟨w, rfl⟩, ⟨u, rfl⟩⟩
    | .inl _, .inl _, hadj | .inr _, .inr _, hadj => by simp at hadj

/-- A digraph isomorphism preserves and reflects adjacency in `toSimpleGraphInclusive`. -/
theorem Iso.toSimpleGraphInclusive_adj_iff {V' : Type*} {D : Digraph V} {E : Digraph V'}
    (φ : D.Iso E) {u v : V} :
    E.toSimpleGraphInclusive.Adj (φ u) (φ v) ↔ D.toSimpleGraphInclusive.Adj u v :=
  φ.toSimpleGraphInclusive.map_rel_iff

/-- Canonical group homomorphism `Aut(D) →* Aut(D.toSimpleGraphInclusive)` induced by taking
inclusive underlying simple graphs. -/
def Iso.toSimpleGraphInclusiveHom (D : Digraph V) :
    (D.Iso D) →* (D.toSimpleGraphInclusive ≃g D.toSimpleGraphInclusive) where
  toFun φ := φ.toSimpleGraphInclusive
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `Digraph.Iso.toSimpleGraphInclusiveHom` at an automorphism `φ`. -/
@[simp] theorem Iso.toSimpleGraphInclusiveHom_apply (D : Digraph V) (φ : D.Iso D) :
    Iso.toSimpleGraphInclusiveHom D φ = φ.toSimpleGraphInclusive := rfl

/-- `Digraph.Iso.toSimpleGraphInclusiveHom` is injective. -/
theorem Iso.injective_toSimpleGraphInclusiveHom (D : Digraph V) :
    Function.Injective (Iso.toSimpleGraphInclusiveHom D) :=
  fun _ _ h ↦ RelIso.ext fun v ↦ RelIso.ext_iff.mp h v

/-- Digraph isomorphisms preserve and reflect bipartite partitions `(U, W)` via image sets. -/
theorem Iso.isBipartiteWith_iff {V' : Type*} {D : Digraph V} {E : Digraph V'}
    (φ : D.Iso E) {U W : Set V} :
    D.IsBipartiteWith U W ↔ E.IsBipartiteWith (φ '' U) (φ '' W) := by
  constructor
  · intro h
    refine ⟨Set.disjoint_left.mpr fun _ ⟨u, hu, hu_eq⟩ ⟨v, hv, hv_eq⟩ ↦
        h.not_mem_right_of_mem_left hu (φ.injective (hu_eq.trans hv_eq.symm) ▸ hv),
      by rw [← Set.image_union, h.union_eq, Set.image_univ, φ.surjective.range_eq],
      fun x y hadj ↦ ?_⟩
    obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    rcases h.mem_of_adj (φ.map_rel_iff.mp hadj) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    exacts [.inl ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, .inr ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩]
  · intro h
    refine ⟨Set.disjoint_left.mpr fun v hvU hvW ↦
        Set.disjoint_left.mp h.disjoint ⟨v, hvU, rfl⟩ ⟨v, hvW, rfl⟩, ?_, fun u v hadj ↦ ?_⟩
    · ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
      rcases (h.union_eq.symm ▸ Set.mem_univ (φ v) : φ v ∈ φ '' U ∪ φ '' W) with
        ⟨u, hu, hu_eq⟩ | ⟨w, hw, hw_eq⟩
      exacts [.inl (φ.injective hu_eq ▸ hu), .inr (φ.injective hw_eq ▸ hw)]
    · rcases h.mem_of_adj (φ.map_rel_iff.mpr hadj) with ⟨hu, hv⟩ | ⟨hu, hv⟩
      exacts [.inl ⟨φ.injective.mem_set_image.mp hu, φ.injective.mem_set_image.mp hv⟩,
        .inr ⟨φ.injective.mem_set_image.mp hu, φ.injective.mem_set_image.mp hv⟩]
end IsBipartiteWith
end Digraph

namespace SimpleGraph
section BipartiteDigraphBridge
variable {V : Type*}

/-- Lift a simple-graph bipartition `G.IsBipartiteWith U W` with `U ∪ W = Set.univ` to the
bidirected digraph `G.toDigraph`. -/
theorem IsBipartiteWith.toDigraph {G : SimpleGraph V} {U W : Set V}
    (hG : G.IsBipartiteWith U W) (hcov : U ∪ W = Set.univ) :
    G.toDigraph.IsBipartiteWith U W where
  disjoint := hG.disjoint
  union_eq := hcov
  mem_of_adj _ _ hadj := hG.mem_of_adj hadj

/-- Lift a simple-graph bipartition `G.IsBipartiteWith U W` with `IsCompl U W` to `G.toDigraph`. -/
theorem IsBipartiteWith.toDigraph_of_isCompl {G : SimpleGraph V} {U W : Set V}
    (hG : G.IsBipartiteWith U W) (hc : IsCompl U W) :
    G.toDigraph.IsBipartiteWith U W :=
  hG.toDigraph (codisjoint_iff.mp hc.codisjoint)

/-- `G.toDigraph` is bipartite with `(U, W)` iff `G.IsBipartiteWith U W` and `IsCompl U W`. -/
theorem isBipartiteWith_toDigraph_iff {G : SimpleGraph V} {U W : Set V} :
    G.toDigraph.IsBipartiteWith U W ↔ G.IsBipartiteWith U W ∧ IsCompl U W :=
  ⟨fun h ↦ ⟨⟨h.disjoint, h.mem_of_adj⟩, h.isCompl⟩, fun ⟨hG, hc⟩ ↦ hG.toDigraph_of_isCompl hc⟩

/-- `G.toDigraph` is bipartite with `(U, W)` iff `G.IsBipartiteWith U W` and `U ∪ W = Set.univ`. -/
theorem isBipartiteWith_toDigraph_iff_union {G : SimpleGraph V} {U W : Set V} :
    G.toDigraph.IsBipartiteWith U W ↔ G.IsBipartiteWith U W ∧ U ∪ W = Set.univ :=
  ⟨fun h ↦ ⟨⟨h.disjoint, h.mem_of_adj⟩, h.union_eq⟩, fun ⟨hG, hcov⟩ ↦ hG.toDigraph hcov⟩

end BipartiteDigraphBridge
end SimpleGraph

namespace Digraph
/-! ### 2. Color-Preserving and Color-Switching Automorphisms -/
section ColorPreservingAndSwitching
variable {V : Type*}

/-- The subgroup of digraph automorphisms of `D` preserving a vertex set `U` setwise. -/
def colorPreservingAut (D : Digraph V) (U : Set V) : Subgroup (D.Iso D) where
  carrier := {σ : D.Iso D | ∀ v : V, σ v ∈ U ↔ v ∈ U}
  one_mem' _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ v := (hσ (τ v)).trans (hτ v)
  inv_mem' {σ} hσ v := by have h := hσ (σ⁻¹ v); rw [RelIso.apply_inv_self] at h; exact h.symm

lemma colorPreservingAut_def (D : Digraph V) (U : Set V) :
    (D.colorPreservingAut U : Set (D.Iso D)) = {σ : D.Iso D | ∀ v : V, σ v ∈ U ↔ v ∈ U} := rfl

@[simp, grind =] theorem mem_colorPreservingAut_iff {D : Digraph V} {U : Set V} {σ : D.Iso D} :
    σ ∈ D.colorPreservingAut U ↔ ∀ v : V, σ v ∈ U ↔ v ∈ U := .rfl

/-- An automorphism belongs to `D.colorPreservingAut U` if and only if `σ '' U = U`. -/
theorem mem_colorPreservingAut_iff_image {D : Digraph V} {U : Set V} {σ : D.Iso D} :
    σ ∈ D.colorPreservingAut U ↔ σ '' U = U := by
  refine ⟨fun h ↦ Set.ext fun w ↦ ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (h v).mpr hv, fun hw ↦
      ⟨σ⁻¹ w, (h (σ⁻¹ w)).mp (by rwa [RelIso.apply_inv_self]), RelIso.apply_inv_self σ w⟩⟩,
    fun himg v ↦ ⟨fun hσv ↦ ?_, fun hv ↦ himg ▸ ⟨v, hv, rfl⟩⟩⟩
  obtain ⟨u, hu, hu_eq⟩ := (himg.symm ▸ hσv : σ v ∈ σ '' U); exact σ.injective hu_eq ▸ hu

@[simp] theorem colorPreservingAut_compl (D : Digraph V) (U : Set V) :
    D.colorPreservingAut Uᶜ = D.colorPreservingAut U := by
  ext σ; simp [mem_colorPreservingAut_iff, not_iff_not]

/-- The color-preserving subgroup of `{v}` equals the vertex stabilizer of `v`. -/
theorem colorPreservingAut_singleton_eq_stabilizer (D : Digraph V) (v : V) :
    D.colorPreservingAut {v} = MulAction.stabilizer (D.Iso D) v := by
  ext σ; simp only [mem_colorPreservingAut_iff, Set.mem_singleton_iff, MulAction.mem_stabilizer_iff,
    RelIso.smul_def]
  exact ⟨fun h ↦ (h v).mpr rfl, fun h w ↦ by rw [← h, σ.apply_eq_iff_eq, h]⟩

/-- `D.colorPreservingAut U` is the pullback along `Digraph.Iso.toPermHom D` of the setwise
stabilizer `MulAction.stabilizer (Equiv.Perm V) U`. -/
theorem colorPreservingAut_eq_comap_stabilizer (D : Digraph V) (U : Set V) :
    D.colorPreservingAut U =
      (MulAction.stabilizer (Equiv.Perm V) U).comap (Iso.toPermHom D) := by
  ext σ; rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, mem_colorPreservingAut_iff_image]
  rfl

/-- Membership in `D.colorPreservingAut U` via `Digraph.Iso.toPermHom D` and
`MulAction.stabilizer (Equiv.Perm V) U`. -/
theorem mem_colorPreservingAut_iff_stabilizer {D : Digraph V} {U : Set V} {σ : D.Iso D} :
    σ ∈ D.colorPreservingAut U ↔
      Iso.toPermHom D σ ∈ MulAction.stabilizer (Equiv.Perm V) U := by
  rw [colorPreservingAut_eq_comap_stabilizer, Subgroup.mem_comap]

/-- `D.colorPreservingAut U` equals the pullback along `Iso.toSimpleGraphInclusiveHom D` of the
setwise stabilizer of `U` in `Aut(D.toSimpleGraphInclusive)`. -/
theorem colorPreservingAut_eq_comap_toSimpleGraphInclusive (D : Digraph V) (U : Set V) :
    D.colorPreservingAut U =
      (MulAction.stabilizer (D.toSimpleGraphInclusive ≃g D.toSimpleGraphInclusive) U).comap
        (Iso.toSimpleGraphInclusiveHom D) := by
  ext σ; rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, mem_colorPreservingAut_iff_image]
  rfl

/-- `D.colorPreservingAut U` is contained in the pullback along `Iso.toSimpleGraphInclusiveHom D`
of the setwise stabilizer of `U` in `Aut(D.toSimpleGraphInclusive)`. -/
theorem colorPreservingAut_le_comap_toSimpleGraphInclusive (D : Digraph V) (U : Set V) :
    D.colorPreservingAut U ≤
      (MulAction.stabilizer (D.toSimpleGraphInclusive ≃g D.toSimpleGraphInclusive) U).comap
        (Iso.toSimpleGraphInclusiveHom D) :=
  (D.colorPreservingAut_eq_comap_toSimpleGraphInclusive U).le

namespace IsBipartiteWith
variable {D : Digraph V} {U W : Set V}

/-- In `(U, W)`, preserving `W` equals preserving `U`. -/
theorem colorPreservingAut_eq (h : D.IsBipartiteWith U W) :
    D.colorPreservingAut W = D.colorPreservingAut U := by
  rw [← h.compl_left_eq_right, colorPreservingAut_compl]

theorem mem_colorPreservingAut_iff_right (h : D.IsBipartiteWith U W) {σ : D.Iso D} :
    σ ∈ D.colorPreservingAut U ↔ ∀ v : V, σ v ∈ W ↔ v ∈ W := by
  rw [← h.colorPreservingAut_eq, mem_colorPreservingAut_iff]

theorem mem_colorPreservingAut_iff_and (h : D.IsBipartiteWith U W) {σ : D.Iso D} :
    σ ∈ D.colorPreservingAut U ↔ (∀ v : V, σ v ∈ U ↔ v ∈ U) ∧ (∀ v : V, σ v ∈ W ↔ v ∈ W) :=
  ⟨fun hσ ↦ ⟨hσ, h.mem_colorPreservingAut_iff_right.mp hσ⟩, fun hσ ↦ hσ.1⟩

theorem mem_colorPreservingAut_iff_imp (h : D.IsBipartiteWith U W) {σ : D.Iso D} :
    σ ∈ D.colorPreservingAut U ↔ ∀ v : V, (v ∈ U → σ v ∈ U) ∧ (v ∈ W → σ v ∈ W) := by
  refine ⟨fun hσ v ↦ ⟨(hσ v).mpr, (h.mem_colorPreservingAut_iff_right.mp hσ v).mpr⟩,
    fun hσ v ↦ ⟨fun hσv ↦ ?_, fun hv ↦ (hσ v).1 hv⟩⟩
  by_contra hvU
  exact h.not_mem_right_of_mem_left hσv ((hσ v).2 (h.mem_right_iff_not_mem_left.mpr hvU))
end IsBipartiteWith

/-- An automorphism `σ : D.Iso D` is color-switching with respect to `(U, W)` if it maps `U` into
`W` and `W` into `U`. -/
def IsColorSwitching {D : Digraph V} (σ : D.Iso D) (U W : Set V) : Prop :=
  ∀ v : V, (v ∈ U → σ v ∈ W) ∧ (v ∈ W → σ v ∈ U)

lemma isColorSwitching_def {D : Digraph V} (σ : D.Iso D) (U W : Set V) :
    IsColorSwitching σ U W = ∀ v : V, (v ∈ U → σ v ∈ W) ∧ (v ∈ W → σ v ∈ U) := rfl

@[grind =] theorem isColorSwitching_iff {D : Digraph V} {σ : D.Iso D} {U W : Set V} :
    IsColorSwitching σ U W ↔ ∀ v : V, (v ∈ U → σ v ∈ W) ∧ (v ∈ W → σ v ∈ U) := .rfl

/-- Being color-switching is symmetric in `U` and `W`. -/
theorem IsColorSwitching.symm {D : Digraph V} {σ : D.Iso D} {U W : Set V}
    (h : IsColorSwitching σ U W) : IsColorSwitching σ W U := fun v ↦ (h v).symm

theorem isColorSwitching_comm {D : Digraph V} {σ : D.Iso D} {U W : Set V} :
    IsColorSwitching σ U W ↔ IsColorSwitching σ W U :=
  ⟨IsColorSwitching.symm, IsColorSwitching.symm⟩

/-- A color-switching automorphism induces a color-switching simple-graph automorphism on
`D.toSimpleGraphInclusive`. -/
theorem IsColorSwitching.toSimpleGraphInclusive {D : Digraph V} {σ : D.Iso D} {U W : Set V}
    (h : IsColorSwitching σ U W) :
    ∀ v : V, (v ∈ U → σ.toSimpleGraphInclusive v ∈ W) ∧ (v ∈ W → σ.toSimpleGraphInclusive v ∈ U) :=
  h

/-- Characterization of `IsColorSwitching` through the underlying permutation
`Digraph.Iso.toPermHom D σ`. -/
theorem isColorSwitching_iff_toPermHom {D : Digraph V} {σ : D.Iso D} {U W : Set V} :
    IsColorSwitching σ U W ↔
      ∀ v : V, (v ∈ U → Iso.toPermHom D σ v ∈ W) ∧ (v ∈ W → Iso.toPermHom D σ v ∈ U) := .rfl

namespace IsBipartiteWith
variable {D : Digraph V} {U W : Set V}

theorem isColorSwitching_iff (h : D.IsBipartiteWith U W) {σ : D.Iso D} :
    IsColorSwitching σ U W ↔ ∀ v : V, (σ v ∈ W ↔ v ∈ U) ∧ (σ v ∈ U ↔ v ∈ W) := by
  refine ⟨fun hsw v ↦ ⟨⟨fun hσv ↦ ?_, (hsw v).1⟩, ⟨fun hσv ↦ ?_, (hsw v).2⟩⟩,
    fun hiff v ↦ ⟨(hiff v).1.mpr, (hiff v).2.mpr⟩⟩
  · by_contra hvU
    exact h.not_mem_left_of_mem_right hσv ((hsw v).2 (h.mem_right_iff_not_mem_left.mpr hvU))
  · by_contra hvW
    exact h.not_mem_right_of_mem_left hσv ((hsw v).1 (h.mem_left_iff_not_mem_right.mpr hvW))

theorem isColorSwitching_iff_image (h : D.IsBipartiteWith U W) {σ : D.Iso D} :
    IsColorSwitching σ U W ↔ σ '' U = W ∧ σ '' W = U := by
  rw [h.isColorSwitching_iff]; constructor
  · intro hiff; refine ⟨Set.ext fun w ↦ ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (hiff v).1.mpr hv, fun hw ↦
        ⟨σ⁻¹ w, (hiff (σ⁻¹ w)).1.mp (by rwa [RelIso.apply_inv_self]), RelIso.apply_inv_self σ w⟩⟩,
      Set.ext fun u ↦ ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ (hiff v).2.mpr hv, fun hu ↦
        ⟨σ⁻¹ u, (hiff (σ⁻¹ u)).2.mp (by rwa [RelIso.apply_inv_self]), RelIso.apply_inv_self σ u⟩⟩⟩
  · rintro ⟨hUW, hWU⟩ v; refine ⟨⟨fun hσv ↦ ?_, fun hv ↦ hUW ▸ ⟨v, hv, rfl⟩⟩,
      ⟨fun hσv ↦ ?_, fun hv ↦ hWU ▸ ⟨v, hv, rfl⟩⟩⟩
    · obtain ⟨u, hu, hu_eq⟩ := (hUW.symm ▸ hσv : σ v ∈ σ '' U); exact σ.injective hu_eq ▸ hu
    · obtain ⟨w, hw, hw_eq⟩ := (hWU.symm ▸ hσv : σ v ∈ σ '' W); exact σ.injective hw_eq ▸ hw

/-- In `(U, W)`, `σ` is color-switching iff `Iso.toPermHom D σ` exchanges `U` and `W` under
pointwise set action. -/
theorem isColorSwitching_iff_toPermHom_smul (h : D.IsBipartiteWith U W) {σ : D.Iso D} :
    IsColorSwitching σ U W ↔ Iso.toPermHom D σ • U = W ∧ Iso.toPermHom D σ • W = U :=
  h.isColorSwitching_iff_image

/-- On a nonempty bipartite digraph, no automorphism is both color-preserving and color-switching.
-/
theorem not_isColorSwitching_of_mem_colorPreservingAut [Nonempty V] (h : D.IsBipartiteWith U W)
    {σ : D.Iso D} (hσ : σ ∈ D.colorPreservingAut U) : ¬ IsColorSwitching σ U W := by
  intro hsw; obtain ⟨v⟩ := ‹Nonempty V›; rcases h.mem_or_mem v with hvU | hvW
  · exact h.not_mem_right_of_mem_left ((hσ v).mpr hvU) ((hsw v).1 hvU)
  · exact h.not_mem_right_of_mem_left ((hsw v).2 hvW)
      ((h.mem_colorPreservingAut_iff_right.mp hσ v).mpr hvW)

/-- On a nonempty bipartite digraph, `1 : D.Iso D` is not color-switching. -/
theorem not_isColorSwitching_one [Nonempty V] (h : D.IsBipartiteWith U W) :
    ¬ IsColorSwitching (1 : D.Iso D) U W :=
  h.not_isColorSwitching_of_mem_colorPreservingAut (Subgroup.one_mem _)

/-- The product of two color-switching automorphisms is color-preserving. -/
theorem mul_mem_colorPreservingAut_of_isColorSwitching (h : D.IsBipartiteWith U W)
    {σ τ : D.Iso D} (hσ : IsColorSwitching σ U W) (hτ : IsColorSwitching τ U W) :
    σ * τ ∈ D.colorPreservingAut U :=
  h.mem_colorPreservingAut_iff_imp.mpr fun v ↦
    ⟨fun hvU ↦ (hσ (τ v)).2 ((hτ v).1 hvU), fun hvW ↦ (hσ (τ v)).1 ((hτ v).2 hvW)⟩

/-- Left multiplication by a color-preserving automorphism preserves color-switching. -/
theorem isColorSwitching_mul_of_mem_left (h : D.IsBipartiteWith U W) {σ τ : D.Iso D}
    (hσ : σ ∈ D.colorPreservingAut U) (hτ : IsColorSwitching τ U W) :
    IsColorSwitching (σ * τ) U W := fun v ↦
  ⟨fun hvU ↦ (h.mem_colorPreservingAut_iff_right.mp hσ (τ v)).mpr ((hτ v).1 hvU),
    fun hvW ↦ (hσ (τ v)).mpr ((hτ v).2 hvW)⟩

/-- Right multiplication by a color-preserving automorphism preserves color-switching. -/
theorem isColorSwitching_mul_of_mem_right (h : D.IsBipartiteWith U W) {σ τ : D.Iso D}
    (hσ : IsColorSwitching σ U W) (hτ : τ ∈ D.colorPreservingAut U) :
    IsColorSwitching (σ * τ) U W := fun v ↦
  ⟨fun hvU ↦ (hσ (τ v)).1 ((hτ v).mpr hvU),
    fun hvW ↦ (hσ (τ v)).2 ((h.mem_colorPreservingAut_iff_right.mp hτ v).mpr hvW)⟩
end IsBipartiteWith
end ColorPreservingAndSwitching

/-! ### 3. Connected Bipartite Dichotomy and Index-2 Theorem -/

section ConnectedIndexTwo
variable {V : Type*}

private lemma walk_part_invariant {D : Digraph V} {U W P₁ P₂ : Set V}
    (h : D.IsBipartiteWith U W) (hP : D.IsBipartiteWith P₁ P₂) (σ : D.Iso D) {u v : V}
    (p : D.toSimpleGraphInclusive.Walk u v) (hu : (u ∈ U → σ u ∈ P₁) ∧ (u ∈ W → σ u ∈ P₂)) :
    (v ∈ U → σ v ∈ P₁) ∧ (v ∈ W → σ v ∈ P₂) := by
  induction p with
  | nil => exact hu
  | @cons a b c hadj _ ih =>
    apply ih
    have hadj' : D.toSimpleGraphInclusive.Adj (σ a) (σ b) :=
      (σ.toSimpleGraphInclusive_adj_iff).mpr hadj
    rcases h.toSimpleGraphInclusive.mem_of_adj hadj with ⟨haU, hbW⟩ | ⟨haW, hbU⟩
    · exact ⟨fun hbU ↦ (h.not_mem_right_of_mem_left hbU hbW).elim,
        fun _ ↦ hP.toSimpleGraphInclusive.mem_of_mem_adj (hu.1 haU) hadj'⟩
    · exact ⟨fun _ ↦ hP.toSimpleGraphInclusive.mem_of_mem_adj' (hu.2 haW) hadj'.symm,
        fun hbW ↦ (h.not_mem_right_of_mem_left hbU hbW).elim⟩

/-- **Connected Bipartite Automorphism Dichotomy**: if `D` is bipartite with parts `(U, W)` and
`D.toSimpleGraphInclusive.Connected`, then every automorphism either lies in
`D.colorPreservingAut U` or satisfies `IsColorSwitching σ U W`. -/
theorem colorPreserving_or_colorSwitching_of_connected {D : Digraph V} {U W : Set V}
    (h : D.IsBipartiteWith U W) (hconn : D.toSimpleGraphInclusive.Connected) (σ : D.Iso D) :
    σ ∈ D.colorPreservingAut U ∨ IsColorSwitching σ U W := by
  obtain ⟨v₀⟩ := hconn.nonempty
  rcases h.mem_or_mem v₀ with hv₀U | hv₀W <;> rcases h.mem_or_mem (σ v₀) with hσv₀U | hσv₀W
  · exact .inl (h.mem_colorPreservingAut_iff_imp.mpr fun v ↦ (hconn.preconnected v₀ v).elim fun p ↦
      walk_part_invariant h h σ p
        ⟨fun _ ↦ hσv₀U, fun hv₀W ↦ (h.not_mem_right_of_mem_left hv₀U hv₀W).elim⟩)
  · exact .inr fun v ↦ (hconn.preconnected v₀ v).elim fun p ↦ walk_part_invariant h h.symm σ p
      ⟨fun _ ↦ hσv₀W, fun hv₀W ↦ (h.not_mem_right_of_mem_left hv₀U hv₀W).elim⟩
  · exact .inr fun v ↦ (hconn.preconnected v₀ v).elim fun p ↦ walk_part_invariant h h.symm σ p
      ⟨fun hv₀U ↦ (h.not_mem_left_of_mem_right hv₀W hv₀U).elim, fun _ ↦ hσv₀U⟩
  · exact .inl (h.mem_colorPreservingAut_iff_imp.mpr fun v ↦ (hconn.preconnected v₀ v).elim fun p ↦
      walk_part_invariant h h σ p
        ⟨fun hv₀U ↦ (h.not_mem_left_of_mem_right hv₀W hv₀U).elim, fun _ ↦ hσv₀W⟩)

/-- `D.colorPreservingAut U` has index `1` if and only if every automorphism preserves `U`. -/
theorem index_colorPreservingAut_eq_one_iff {D : Digraph V} {U : Set V} :
    (D.colorPreservingAut U).index = 1 ↔ ∀ σ : D.Iso D, σ ∈ D.colorPreservingAut U := by
  rw [Subgroup.index_eq_one, Subgroup.eq_top_iff']

namespace IsBipartiteWith
variable {D : Digraph V} {U W : Set V}

/-- Canonical parity homomorphism `Aut(D) →* Equiv.Perm Bool` on a connected bipartite digraph,
sending color-preserving automorphisms to `1` and color-switching ones to `Equiv.swap true false`.
-/
noncomputable def colorSwitchHom (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) : (D.Iso D) →* Equiv.Perm Bool := by
  classical
  have : Nonempty V := hconn.nonempty
  refine
    { toFun := fun σ ↦ if σ ∈ D.colorPreservingAut U then 1 else Equiv.swap true false
      map_one' := by simp
      map_mul' := fun σ τ ↦ ?_ }
  have hnot : ∀ {α : D.Iso D}, α ∈ D.colorPreservingAut U → ¬ IsColorSwitching α U W :=
    fun h1 h2 ↦ h.not_isColorSwitching_of_mem_colorPreservingAut h1 h2
  rcases colorPreserving_or_colorSwitching_of_connected h hconn σ with hσ | hσ <;>
    rcases colorPreserving_or_colorSwitching_of_connected h hconn τ with hτ | hτ
  · simp [hσ, hτ, Subgroup.mul_mem _ hσ hτ]
  · simp [hσ, (show τ ∉ D.colorPreservingAut U from fun hm ↦ hnot hm hτ),
      (show σ * τ ∉ D.colorPreservingAut U from
        fun hm ↦ hnot hm (h.isColorSwitching_mul_of_mem_left hσ hτ))]
  · simp [(show σ ∉ D.colorPreservingAut U from fun hm ↦ hnot hm hσ), hτ,
      (show σ * τ ∉ D.colorPreservingAut U from
        fun hm ↦ hnot hm (h.isColorSwitching_mul_of_mem_right hσ hτ))]
  · simp [(show σ ∉ D.colorPreservingAut U from fun hm ↦ hnot hm hσ),
      (show τ ∉ D.colorPreservingAut U from fun hm ↦ hnot hm hτ),
      h.mul_mem_colorPreservingAut_of_isColorSwitching hσ hτ, Equiv.swap_mul_self]

lemma colorSwitchHom_def (h : D.IsBipartiteWith U W) (hconn : D.toSimpleGraphInclusive.Connected)
    (σ : D.Iso D) : h.colorSwitchHom hconn σ = @ite (Equiv.Perm Bool)
      (σ ∈ D.colorPreservingAut U) (Classical.propDecidable _) 1 (Equiv.swap true false) := rfl

/-- Evaluation of `IsBipartiteWith.colorSwitchHom` on a color-preserving automorphism. -/
theorem colorSwitchHom_apply_of_mem (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) {σ : D.Iso D}
    (hσ : σ ∈ D.colorPreservingAut U) : h.colorSwitchHom hconn σ = 1 := by
  classical
  rw [colorSwitchHom_def]; simp [hσ]

/-- Evaluation of `IsBipartiteWith.colorSwitchHom` on a color-switching automorphism. -/
theorem colorSwitchHom_apply_of_isColorSwitching (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) {σ : D.Iso D}
    (hσ : IsColorSwitching σ U W) : h.colorSwitchHom hconn σ = Equiv.swap true false := by
  classical
  have : Nonempty V := hconn.nonempty
  have hnot : σ ∉ D.colorPreservingAut U :=
    fun hm ↦ h.not_isColorSwitching_of_mem_colorPreservingAut hm hσ
  rw [colorSwitchHom_def]; simp [hnot]

@[simp] theorem colorSwitchHom_eq_one_iff (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) {σ : D.Iso D} :
    h.colorSwitchHom hconn σ = 1 ↔ σ ∈ D.colorPreservingAut U := by
  classical
  rw [colorSwitchHom_def]
  split_ifs with hσ
  · exact iff_of_true rfl hσ
  · refine iff_of_false (fun heq ↦ ?_) hσ
    have hf := congrArg (fun p : Equiv.Perm Bool ↦ p true) heq; simp at hf

/-- On a connected bipartite digraph, `h.colorSwitchHom hconn σ = Equiv.swap true false` if and
only if `σ` is color-switching. -/
@[simp] theorem colorSwitchHom_eq_swap_iff (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) {σ : D.Iso D} :
    h.colorSwitchHom hconn σ = Equiv.swap true false ↔ IsColorSwitching σ U W := by
  refine ⟨fun hsw ↦ ?_, h.colorSwitchHom_apply_of_isColorSwitching hconn⟩
  refine (colorPreserving_or_colorSwitching_of_connected h hconn σ).resolve_left fun hm ↦ ?_
  rw [h.colorSwitchHom_apply_of_mem hconn hm] at hsw
  have hf := congrArg (fun p : Equiv.Perm Bool ↦ p true) hsw; simp at hf

@[simp] theorem ker_colorSwitchHom (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) :
    (h.colorSwitchHom hconn).ker = D.colorPreservingAut U := by
  ext σ; exact h.colorSwitchHom_eq_one_iff hconn

/-- On a connected bipartite digraph, `D.colorPreservingAut U` is normal in `D.Iso D`. -/
theorem normal_colorPreservingAut (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) : (D.colorPreservingAut U).Normal := by
  rw [← h.ker_colorSwitchHom hconn]; exact MonoidHom.normal_ker _

/-- Canonical quotient group isomorphism `Aut(D) ⧸ (h.colorSwitchHom hconn).ker ≃*
(h.colorSwitchHom hconn).range` induced by the first isomorphism theorem. -/
noncomputable def quotientKerColorSwitchHomEquivRange (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) :
    (D.Iso D ⧸ (h.colorSwitchHom hconn).ker) ≃* (h.colorSwitchHom hconn).range :=
  QuotientGroup.quotientKerEquivRange (h.colorSwitchHom hconn)

/-- Canonical quotient group isomorphism `Aut(D) ⧸ D.colorPreservingAut U ≃* (h.colorSwitchHom
hconn).range` induced by the first isomorphism theorem. -/
noncomputable def quotientColorPreservingAutEquivRange (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) [(D.colorPreservingAut U).Normal] :
    (D.Iso D ⧸ D.colorPreservingAut U) ≃* (h.colorSwitchHom hconn).range :=
  (QuotientGroup.quotientMulEquivOfEq (h.ker_colorSwitchHom hconn).symm).trans
    (QuotientGroup.quotientKerEquivRange (h.colorSwitchHom hconn))

/-- `h.colorSwitchHom hconn` factors through the canonical quotient map onto
`D.Iso D ⧸ D.colorPreservingAut U`. -/
theorem lift_colorSwitchHom_comp_mk' (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) [(D.colorPreservingAut U).Normal] :
    (QuotientGroup.lift (D.colorPreservingAut U) (h.colorSwitchHom hconn)
      (h.ker_colorSwitchHom hconn).ge).comp (QuotientGroup.mk' (D.colorPreservingAut U)) =
      h.colorSwitchHom hconn :=
  QuotientGroup.lift_comp_mk' (D.colorPreservingAut U) (h.colorSwitchHom hconn) _

/-- On a connected bipartite digraph, `(D.colorPreservingAut U).index ∣ 2`. -/
theorem index_colorPreservingAut_dvd_two (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) : (D.colorPreservingAut U).index ∣ 2 := by
  rw [← h.ker_colorSwitchHom hconn, Subgroup.index_ker]
  have hdvd := Subgroup.card_subgroup_dvd_card (h.colorSwitchHom hconn).range
  rw [Nat.card_perm] at hdvd; simpa using hdvd

/-- On a connected bipartite digraph, `(D.colorPreservingAut U).index ≤ 2`. -/
theorem index_colorPreservingAut_le_two (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) : (D.colorPreservingAut U).index ≤ 2 :=
  Nat.le_of_dvd zero_lt_two (h.index_colorPreservingAut_dvd_two hconn)

/-- On a connected bipartite digraph, `(D.colorPreservingAut U).index` equals `1` or `2`. -/
theorem index_colorPreservingAut_eq_one_or_two (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) :
    (D.colorPreservingAut U).index = 1 ∨ (D.colorPreservingAut U).index = 2 := by
  have hpos : 0 < (D.colorPreservingAut U).index :=
    Nat.pos_of_dvd_of_pos (h.index_colorPreservingAut_dvd_two hconn) zero_lt_two
  have hle := h.index_colorPreservingAut_le_two hconn
  interval_cases idx : (D.colorPreservingAut U).index <;> simp_all

/-- On a connected bipartite digraph, `D.colorPreservingAut U` has index `2` iff some automorphism
is color-switching. -/
theorem index_colorPreservingAut_eq_two_iff (h : D.IsBipartiteWith U W)
    (hconn : D.toSimpleGraphInclusive.Connected) :
    (D.colorPreservingAut U).index = 2 ↔ ∃ σ : D.Iso D, IsColorSwitching σ U W := by
  have : Nonempty V := hconn.nonempty; constructor
  · intro hidx; by_contra hno; push Not at hno
    have h1 := index_colorPreservingAut_eq_one_iff.mpr fun σ ↦
      (colorPreserving_or_colorSwitching_of_connected h hconn σ).resolve_right (hno σ); omega
  · rintro ⟨σ, hσ⟩
    have hne : (D.colorPreservingAut U).index ≠ 1 := by
      rw [ne_eq, index_colorPreservingAut_eq_one_iff]
      exact fun hall ↦ h.not_isColorSwitching_of_mem_colorPreservingAut (hall σ) hσ
    exact (h.index_colorPreservingAut_eq_one_or_two hconn).resolve_left hne

end IsBipartiteWith
end ConnectedIndexTwo

/-! ### 4. Component Automorphism Product for Disconnected Partitions -/

section DisjointUnionAut
variable {V ι : Type*}

/-- Every vertex belongs to a unique part of a pairwise disjoint covering family. -/
theorem existsUnique_mem_of_pairwise_disjoint_iUnion {S : ι → Set V}
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ i, S i = Set.univ) (v : V) :
    ∃! i : ι, v ∈ S i := by
  rcases Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v : v ∈ ⋃ i, S i) with ⟨i, hi⟩
  refine ⟨i, hi, fun j hj ↦ ?_⟩; by_contra hne
  exact Set.disjoint_left.mp (hdisj (Ne.symm hne)) hi hj

/-- Given a pairwise disjoint covering family `S : ι → Set V` with no arcs between distinct
parts, the componentwise gluing map embeds `Π i, Aut(D[S i])` injectively into `D.Iso D`. -/
noncomputable def disjointUnionAutHom (D : Digraph V) (S : ι → Set V)
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ i, S i = Set.univ)
    (hno : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ S i → v ∈ S j → ¬ D.Adj u v) :
    ((i : ι) → (D.induce (S i)).Iso (D.induce (S i))) →* D.Iso D :=
  let e := Set.sigmaEquiv S (existsUnique_mem_of_pairwise_disjoint_iUnion hdisj hcov)
  { toFun := fun f ↦
      { toEquiv := e.symm.trans ((Equiv.sigmaCongrRight fun i ↦ (f i).toEquiv).trans e)
        map_rel_iff' := fun {u v} ↦ by
          obtain ⟨i, hu, _⟩ := existsUnique_mem_of_pairwise_disjoint_iUnion hdisj hcov u
          obtain ⟨j, hv, _⟩ := existsUnique_mem_of_pairwise_disjoint_iUnion hdisj hcov v
          have hsu : e.symm u = ⟨i, ⟨u, hu⟩⟩ := e.symm_apply_eq.mpr rfl
          have hsv : e.symm v = ⟨j, ⟨v, hv⟩⟩ := e.symm_apply_eq.mpr rfl
          change D.Adj (e ((Equiv.sigmaCongrRight fun k ↦ (f k).toEquiv) (e.symm u)))
              (e ((Equiv.sigmaCongrRight fun k ↦ (f k).toEquiv) (e.symm v))) ↔ D.Adj u v
          rw [hsu, hsv]; change D.Adj (f i ⟨u, hu⟩).1 (f j ⟨v, hv⟩).1 ↔ D.Adj u v
          by_cases hij : i = j
          · subst hij; simpa [induce_adj] using (f i).map_rel_iff (a := ⟨u, hu⟩) (b := ⟨v, hv⟩)
          · exact iff_of_false (hno hij (f i ⟨u, hu⟩).2 (f j ⟨v, hv⟩).2) (hno hij hu hv) }
    map_one' := by
      ext v; obtain ⟨i, hv, _⟩ := existsUnique_mem_of_pairwise_disjoint_iUnion hdisj hcov v
      have hsv : e.symm v = ⟨i, ⟨v, hv⟩⟩ := e.symm_apply_eq.mpr rfl
      change e ((Equiv.sigmaCongrRight fun k ↦
        ((1 : (j : ι) → (D.induce (S j)).Iso (D.induce (S j))) k).toEquiv) (e.symm v)) = v
      rw [hsv]; rfl
    map_mul' := fun f g ↦ by
      ext v; obtain ⟨i, hv, _⟩ := existsUnique_mem_of_pairwise_disjoint_iUnion hdisj hcov v
      have hsv : e.symm v = ⟨i, ⟨v, hv⟩⟩ := e.symm_apply_eq.mpr rfl
      have hsgv : e.symm (g i ⟨v, hv⟩).1 = ⟨i, g i ⟨v, hv⟩⟩ := e.symm_apply_eq.mpr rfl
      change e ((Equiv.sigmaCongrRight fun k ↦ ((f * g) k).toEquiv) (e.symm v)) =
        e ((Equiv.sigmaCongrRight fun k ↦ (f k).toEquiv)
          (e.symm (e ((Equiv.sigmaCongrRight fun k ↦ (g k).toEquiv) (e.symm v)))))
      rw [hsv]; change (f i (g i ⟨v, hv⟩)).1 = e ((Equiv.sigmaCongrRight fun k ↦ (f k).toEquiv)
        (e.symm (g i ⟨v, hv⟩).1)); rw [hsgv]; rfl }

lemma disjointUnionAutHom_def (D : Digraph V) (S : ι → Set V) (hdisj : Pairwise (Disjoint on S))
    (hcov : ⋃ i, S i = Set.univ)
    (hno : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ S i → v ∈ S j → ¬ D.Adj u v)
    (f : (i : ι) → (D.induce (S i)).Iso (D.induce (S i))) (v : V) :
    (D.disjointUnionAutHom S hdisj hcov hno f) v =
      let e := Set.sigmaEquiv S (existsUnique_mem_of_pairwise_disjoint_iUnion hdisj hcov)
      e ((Equiv.sigmaCongrRight fun i ↦ (f i).toEquiv) (e.symm v)) := rfl

/-- On `v ∈ S i`, `D.disjointUnionAutHom S hdisj hcov hno f` acts by `f i`. -/
theorem disjointUnionAutHom_apply_of_mem (D : Digraph V) (S : ι → Set V)
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ i, S i = Set.univ)
    (hno : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ S i → v ∈ S j → ¬ D.Adj u v)
    (f : (i : ι) → (D.induce (S i)).Iso (D.induce (S i))) {i : ι} {v : V} (hv : v ∈ S i) :
    D.disjointUnionAutHom S hdisj hcov hno f v = (f i ⟨v, hv⟩).1 := by
  let e := Set.sigmaEquiv S (existsUnique_mem_of_pairwise_disjoint_iUnion hdisj hcov)
  have hsymm : e.symm v = ⟨i, ⟨v, hv⟩⟩ := e.symm_apply_eq.mpr rfl
  change e ((Equiv.sigmaCongrRight fun j ↦ (f j).toEquiv) (e.symm v)) = (f i ⟨v, hv⟩).1
  rw [hsymm]; rfl

/-- On `v ∈ S i`, `(D.disjointUnionAutHom S hdisj hcov hno f).symm` acts by `(f i).symm`. -/
theorem disjointUnionAutHom_symm_apply_of_mem (D : Digraph V) (S : ι → Set V)
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ i, S i = Set.univ)
    (hno : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ S i → v ∈ S j → ¬ D.Adj u v)
    (f : (i : ι) → (D.induce (S i)).Iso (D.induce (S i))) {i : ι} {v : V} (hv : v ∈ S i) :
    (D.disjointUnionAutHom S hdisj hcov hno f).symm v = ((f i).symm ⟨v, hv⟩).1 := by
  change (D.disjointUnionAutHom S hdisj hcov hno f)⁻¹ v = ((f i)⁻¹ ⟨v, hv⟩).1
  rw [← map_inv]; exact D.disjointUnionAutHom_apply_of_mem S hdisj hcov hno f⁻¹ hv

@[simp] theorem mem_disjointUnionAutHom_iff (D : Digraph V) (S : ι → Set V)
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ i, S i = Set.univ)
    (hno : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ S i → v ∈ S j → ¬ D.Adj u v)
    (f : (i : ι) → (D.induce (S i)).Iso (D.induce (S i))) (i : ι) (v : V) :
    D.disjointUnionAutHom S hdisj hcov hno f v ∈ S i ↔ v ∈ S i := by
  refine ⟨fun hfv ↦ ?_, fun hv ↦
    (D.disjointUnionAutHom_apply_of_mem S hdisj hcov hno f hv).symm ▸ (f i ⟨v, hv⟩).2⟩
  obtain ⟨j, hvj, _⟩ := existsUnique_mem_of_pairwise_disjoint_iUnion hdisj hcov v
  rw [D.disjointUnionAutHom_apply_of_mem S hdisj hcov hno f hvj] at hfv
  by_cases hij : j = i
  · exact hij ▸ hvj
  · exact (Set.disjoint_left.mp (hdisj hij) (f j ⟨v, hvj⟩).2 hfv).elim

/-- The componentwise gluing homomorphism `Digraph.disjointUnionAutHom` is injective. -/
theorem injective_disjointUnionAutHom (D : Digraph V) (S : ι → Set V)
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ i, S i = Set.univ)
    (hno : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ S i → v ∈ S j → ¬ D.Adj u v) :
    Function.Injective (D.disjointUnionAutHom S hdisj hcov hno) := by
  intro f g hfg; funext i; ext ⟨v, hv⟩
  have hval := RelIso.ext_iff.mp hfg v
  rw [D.disjointUnionAutHom_apply_of_mem S hdisj hcov hno f hv,
    D.disjointUnionAutHom_apply_of_mem S hdisj hcov hno g hv] at hval; exact hval

/-- Composing `Digraph.disjointUnionAutHom` with `Digraph.Iso.toPermHom D` factors through
`Equiv.Perm.sigmaCongrRightHom` conjugated by `Set.sigmaEquiv`. -/
theorem toPermHom_comp_disjointUnionAutHom (D : Digraph V) (S : ι → Set V)
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ i, S i = Set.univ)
    (hno : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ S i → v ∈ S j → ¬ D.Adj u v) :
    (Iso.toPermHom D).comp (D.disjointUnionAutHom S hdisj hcov hno) =
      (Equiv.permCongrHom
        (Set.sigmaEquiv S
          (existsUnique_mem_of_pairwise_disjoint_iUnion hdisj hcov))).toMonoidHom.comp
        ((Equiv.Perm.sigmaCongrRightHom fun i : ι ↦ S i).comp
          (MonoidHom.pi fun i : ι ↦
            (Iso.toPermHom (D.induce (S i))).comp (Pi.evalMonoidHom _ i))) := by
  ext f v; rfl
end DisjointUnionAut

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- `Digraph.Iso.toPermHom (⊥ : Digraph V)` is bijective. -/
theorem Iso.bijective_toPermHom_bot (V : Type*) :
    Function.Bijective (Iso.toPermHom (⊥ : Digraph V)) :=
  ⟨Iso.injective_toPermHom (⊥ : Digraph V), fun e ↦ ⟨⟨e, Iff.rfl⟩, rfl⟩⟩

/-- Canonical group isomorphism `(⊥ : Digraph V).Iso (⊥ : Digraph V) ≃* Equiv.Perm V`,
realizing the bijectivity of `Digraph.Iso.toPermHom (⊥ : Digraph V)`. -/
noncomputable def botEquivPerm (V : Type*) :
    ((⊥ : Digraph V).Iso (⊥ : Digraph V)) ≃* Equiv.Perm V :=
  MulEquiv.ofBijective (Iso.toPermHom (⊥ : Digraph V)) (Iso.bijective_toPermHom_bot V)

lemma botEquivPerm_def (V : Type*) (σ : (⊥ : Digraph V).Iso (⊥ : Digraph V)) :
    botEquivPerm V σ = σ.toEquiv := rfl

@[simp] theorem botEquivPerm_apply (V : Type*) (σ : (⊥ : Digraph V).Iso (⊥ : Digraph V))
    (v : V) : botEquivPerm V σ v = σ v := rfl

@[simp] theorem botEquivPerm_symm_apply (V : Type*) (e : Equiv.Perm V) (v : V) :
    (botEquivPerm V).symm e v = e v := by
  have h : (botEquivPerm V).symm e = ⟨e, Iff.rfl⟩ :=
    (botEquivPerm V).injective (by simp [botEquivPerm_def])
  rw [h]; rfl

/-- Converting `botEquivPerm V` to a monoid homomorphism recovers `Digraph.Iso.toPermHom ⊥`. -/
theorem botEquivPerm_toMonoidHom (V : Type*) :
    (botEquivPerm V).toMonoidHom = Iso.toPermHom (⊥ : Digraph V) := rfl

/-- The automorphism group of the empty digraph `⊥` acts pretransitively on `V`. -/
theorem botIso_isPretransitive (V : Type*) :
    MulAction.IsPretransitive ((⊥ : Digraph V).Iso (⊥ : Digraph V)) V where
  exists_smul_eq u v := by
    classical
    refine ⟨(botEquivPerm V).symm (Equiv.swap u v), by simp [RelIso.smul_def]⟩

/-- For any vertex `v : V`, `(⊥ : Digraph V).colorPreservingAut {v}ᶜ` has index `Nat.card V`. -/
theorem index_colorPreservingAut_bot_compl_singleton (V : Type*) (v : V) :
    ((⊥ : Digraph V).colorPreservingAut {v}ᶜ).index = Nat.card V := by
  have : MulAction.IsPretransitive ((⊥ : Digraph V).Iso (⊥ : Digraph V)) V :=
    botIso_isPretransitive V
  rw [colorPreservingAut_compl, colorPreservingAut_singleton_eq_stabilizer]
  exact MulAction.index_stabilizer_of_transitive ((⊥ : Digraph V).Iso (⊥ : Digraph V)) v

/-- The symmetric single-edge digraph `0 ↔ 1` on `Fin 2`. -/
def symmEdgeFinTwo : Digraph (Fin 2) where Adj u v := u ≠ v

lemma symmEdgeFinTwo_def : symmEdgeFinTwo = ⟨fun u v ↦ u ≠ v⟩ := rfl

@[simp, grind =] theorem symmEdgeFinTwo_adj (u v : Fin 2) :
    symmEdgeFinTwo.Adj u v ↔ u ≠ v := .rfl

/-- The transposition `0 ↔ 1` as an automorphism of `symmEdgeFinTwo`. -/
def symmEdgeFinTwoSwap : symmEdgeFinTwo.Iso symmEdgeFinTwo where
  toEquiv := Equiv.swap 0 1
  map_rel_iff' := by intro u v; simp only [symmEdgeFinTwo_adj, ne_eq, Equiv.apply_eq_iff_eq]

@[simp] theorem symmEdgeFinTwoSwap_apply (v : Fin 2) :
    symmEdgeFinTwoSwap v = Equiv.swap 0 1 v := rfl

/-- The symmetric edge `0 ↔ 1` on `Fin 2` is bipartite with parts `({0}, {1})`. -/
theorem isBipartiteWith_symmEdgeFinTwo : symmEdgeFinTwo.IsBipartiteWith {0} {1} where
  disjoint := Set.disjoint_left.mpr fun v hv0 hv1 ↦ by fin_cases v <;> simp_all
  union_eq := by ext v; fin_cases v <;> simp
  mem_of_adj u v hadj := by fin_cases u <;> fin_cases v <;> simp_all

/-- The inclusive underlying simple graph of `symmEdgeFinTwo` is connected. -/
theorem connected_symmEdgeFinTwo : symmEdgeFinTwo.toSimpleGraphInclusive.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : symmEdgeFinTwo.toSimpleGraphInclusive.Adj 0 1 :=
    ⟨Fin.zero_ne_one, .inl Fin.zero_ne_one⟩
  fin_cases u <;> fin_cases v <;>
    first | exact .refl _ | exact h01.reachable | exact h01.symm.reachable

/-- The transposition `symmEdgeFinTwoSwap` is color-switching with respect to `({0}, {1})`. -/
theorem isColorSwitching_symmEdgeFinTwoSwap : IsColorSwitching symmEdgeFinTwoSwap {0} {1} := by
  intro v; fin_cases v <;> simp

/-- Positive connected color-switching witness on `Fin 2`: index `2`. -/
theorem index_colorPreservingAut_symmEdgeFinTwo :
    (symmEdgeFinTwo.colorPreservingAut {0}).index = 2 :=
  (isBipartiteWith_symmEdgeFinTwo.index_colorPreservingAut_eq_two_iff
    connected_symmEdgeFinTwo).mpr ⟨symmEdgeFinTwoSwap, isColorSwitching_symmEdgeFinTwoSwap⟩

/-- The single directed-arc digraph `0 → 1` on `Fin 2`. -/
def dirEdgeFinTwo : Digraph (Fin 2) where Adj u v := u = 0 ∧ v = 1

lemma dirEdgeFinTwo_def : dirEdgeFinTwo = ⟨fun u v ↦ u = 0 ∧ v = 1⟩ := rfl

@[simp, grind =] theorem dirEdgeFinTwo_adj (u v : Fin 2) :
    dirEdgeFinTwo.Adj u v ↔ u = 0 ∧ v = 1 := .rfl

/-- The directed arc `0 → 1` on `Fin 2` is bipartite with parts `({0}, {1})`. -/
theorem isBipartiteWith_dirEdgeFinTwo : dirEdgeFinTwo.IsBipartiteWith {0} {1} where
  disjoint := Set.disjoint_left.mpr fun v hv0 hv1 ↦ by fin_cases v <;> simp_all
  union_eq := by ext v; fin_cases v <;> simp
  mem_of_adj u v hadj := by rcases hadj with ⟨rfl, rfl⟩; exact .inl ⟨rfl, rfl⟩

/-- The inclusive underlying simple graph of `dirEdgeFinTwo` is connected. -/
theorem connected_dirEdgeFinTwo : dirEdgeFinTwo.toSimpleGraphInclusive.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : dirEdgeFinTwo.toSimpleGraphInclusive.Adj 0 1 := ⟨Fin.zero_ne_one, .inl ⟨rfl, rfl⟩⟩
  fin_cases u <;> fin_cases v <;>
    first | exact .refl _ | exact h01.reachable | exact h01.symm.reachable

/-- Every automorphism of `0 → 1` on `Fin 2` preserves `{0}` (`colorPreservingAut = ⊤`). -/
theorem colorPreservingAut_dirEdgeFinTwo : dirEdgeFinTwo.colorPreservingAut {0} = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro σ v
  rcases σ.map_rel_iff.mpr ⟨rfl, rfl⟩ with ⟨h0, h1⟩; fin_cases v <;> simp [h0, h1]

/-- Positive connected color-preserving witness on `Fin 2`: index `1`. -/
theorem index_colorPreservingAut_dirEdgeFinTwo :
    (dirEdgeFinTwo.colorPreservingAut {0}).index = 1 := by
  rw [colorPreservingAut_dirEdgeFinTwo, Subgroup.index_top]

/-- The empty digraph `⊥` on `Fin 3` is bipartite with respect to `({0, 1}, {2})`. -/
theorem isBipartiteWith_bot_finThree : (⊥ : Digraph (Fin 3)).IsBipartiteWith {0, 1} {2} where
  disjoint := Set.disjoint_left.mpr fun v hv1 hv2 ↦ by fin_cases v <;> simp at hv1 hv2
  union_eq := by ext v; fin_cases v <;> simp
  mem_of_adj _ _ h := h.elim

/-- The inclusive underlying simple graph of `⊥` on `Fin 3` is not connected. -/
theorem not_connected_bot_finThree : ¬ (⊥ : Digraph (Fin 3)).toSimpleGraphInclusive.Connected := by
  have hbot : (⊥ : Digraph (Fin 3)).toSimpleGraphInclusive = ⊥ := by
    ext u v; simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  rw [hbot]; exact SimpleGraph.not_connected_bot

/-- On `Fin 3`, `(⊥ : Digraph (Fin 3)).colorPreservingAut {0, 1}` has index `3`. -/
theorem index_colorPreservingAut_bot_finThree :
    ((⊥ : Digraph (Fin 3)).colorPreservingAut {0, 1}).index = 3 := by
  have hset : ({0, 1} : Set (Fin 3)) = {2}ᶜ := by ext v; fin_cases v <;> simp
  rw [hset, index_colorPreservingAut_bot_compl_singleton]; simp

/-- Negative non-connected witness on `Fin 3`: `⊥` with `({0, 1}, {2})` has index `> 2`. -/
theorem two_lt_index_colorPreservingAut_bot_finThree :
    2 < ((⊥ : Digraph (Fin 3)).colorPreservingAut {0, 1}).index := by
  rw [index_colorPreservingAut_bot_finThree]; decide

/-- On `⊥ : Digraph (Fin 3)` with `({0, 1}, {2})`, swapping `0 ↔ 2` is neither color-preserving
nor color-switching. -/
theorem exists_fin_three_not_colorPreserving_not_isColorSwitching :
    ∃ σ : (⊥ : Digraph (Fin 3)).Iso (⊥ : Digraph (Fin 3)),
      σ ∉ (⊥ : Digraph (Fin 3)).colorPreservingAut {0, 1} ∧ ¬ IsColorSwitching σ {0, 1} {2} := by
  refine ⟨(botEquivPerm (Fin 3)).symm (Equiv.swap 0 2), ?_, ?_⟩
  · intro h; have hmem := (h 0).mpr (by simp); simp at hmem
  · intro h
    have hmem := (h 1).1 (by simp)
    rw [botEquivPerm_symm_apply] at hmem
    revert hmem; decide

end Witnesses
end Digraph
