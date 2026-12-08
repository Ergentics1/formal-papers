module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.Grid.RectGrid

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.ExcludedGrid.Basic

/-!
# Brambles, Weak Seymour–Thomas Duality, Exact Bramble Numbers, and Weighted Balanced Separators

This module develops graph-minor helpers, the foundations of brambles and hitting sets,
weak Seymour–Thomas bramble-treewidth duality, minor lifting of brambles, exact bramble numbers on
canonical graph families, and Robertson–Seymour weighted balanced separators on `SimpleGraph`:

1. **Minor and grid helpers**: vertex-deletion minors, empty-domain and complete-graph minor
   lemmas, $K_1$- and $K_2$-minor characterizations, arbitrary finite-graph embedding into
   $K_{\lvert W\rvert}$, and monotonicity and $1 \times 1$ base case for rectangular grid minors.
2. **Bramble foundations (`PaperLib.SimpleGraph.Bramble.Touches`,
`PaperLib.SimpleGraph.Bramble.IsBramble`,
   `PaperLib.SimpleGraph.Bramble.IsBrambleCover`, `PaperLib.SimpleGraph.Bramble.brambleOrder`,
   `PaperLib.SimpleGraph.Bramble.brambleNumber`)**:
   touching subsets, brambles, hitting sets, minimum finite hitting-set order, bramble number,
   monotonicity, isomorphism invariance, cardinality bounds, and attainment examples.
3. **Weak bramble duality and minor lifting**: every tree decomposition has a bag hitting every
finite bramble (`PaperLib.SimpleGraph.Bramble.IsTreeDecomposition.exists_bag_isBrambleCover`),
  yielding
   `brambleOrder ℬ ≤ G.treewidth + 1` and `brambleNumber G ≤ G.treewidth + 1`, together with
bramble lifting along minor models (`PaperLib.SimpleGraph.Bramble.brambleLift`) and minor
  monotonicity
   `brambleNumber H ≤ brambleNumber G`.
4. **Exact bramble numbers**: exact formulas on edgeless graphs (`bn(⊥) = 1`), complete graphs
   (`bn(⊤) = Nat.card V`), the $5$-cycle (`bn(C₅) = 3` and `tw(C₅) = 2`), the $1 \times 1$ grid
   (`bn(Γ_{1, 1}) = 1`), and square grids (`bn(Γ_{r, r}) = r + 1` for `2 ≤ r`) via the
   truncated-cross bramble.
5. **Weighted balanced separators (`PaperLib.SimpleGraph.Bramble.vertexWeightSum`,
`PaperLib.SimpleGraph.Bramble.IsWeightedBalancedSeparator`)**: Robertson–Seymour balanced
  separator
   theorem from tree decompositions via heavy-component brambles, giving a $\frac{1}{2}$-balanced
   vertex separator of size at most `G.treewidth + 1` for arbitrary nonnegative real vertex
   weights, with positive and negative separation examples.

## Main declarations

* `PaperLib.SimpleGraph.Bramble.isMinor_induce_compl`,
  `PaperLib.SimpleGraph.Bramble.isMinorModel_of_isEmpty`,
  `PaperLib.SimpleGraph.Bramble.IsMinor.of_isEmpty`, `PaperLib.SimpleGraph.Bramble.isMinor_top`,
  `PaperLib.SimpleGraph.Bramble.isMinor_completeGraph_one`,
  `PaperLib.SimpleGraph.Bramble.isMinor_completeGraph_two_iff_exists_adj`,
  `PaperLib.SimpleGraph.Bramble.isMinor_completeGraph_natCard`,
  `PaperLib.SimpleGraph.Bramble.not_isMinor_completeGraph_natCard_of_not_isMinor`,
  `PaperLib.SimpleGraph.Bramble.rectGridGraph_isMinor_of_le`,
  `PaperLib.SimpleGraph.Bramble.isMinor_rectGridGraph_one`
* `PaperLib.SimpleGraph.Bramble.Touches`, `PaperLib.SimpleGraph.Bramble.IsBramble`,
  `PaperLib.SimpleGraph.Bramble.IsBrambleCover`, `PaperLib.SimpleGraph.Bramble.brambleOrder`,
  `PaperLib.SimpleGraph.Bramble.brambleNumber`, `PaperLib.SimpleGraph.Bramble.isBramble_empty`,
`PaperLib.SimpleGraph.Bramble.isBramble_singleton_singleton`,
  `PaperLib.SimpleGraph.Bramble.brambleOrder_empty`,
  `PaperLib.SimpleGraph.Bramble.brambleOrder_singleton_singleton`,
  `PaperLib.SimpleGraph.Bramble.IsBramble.one_le_brambleOrder`,
  `PaperLib.SimpleGraph.Bramble.IsBramble.brambleOrder_le_natCard`,
`PaperLib.SimpleGraph.Bramble.one_le_brambleNumber`,
  `PaperLib.SimpleGraph.Bramble.brambleNumber_le_natCard`,
  `PaperLib.SimpleGraph.Bramble.exists_isBramble_brambleOrder_eq_brambleNumber`,
  `PaperLib.SimpleGraph.Bramble.brambleOrder_le_iff`,
  `PaperLib.SimpleGraph.Bramble.exists_isBrambleCover_ncard_eq`,
  `PaperLib.SimpleGraph.Bramble.brambleNumber_le_iff`,
`PaperLib.SimpleGraph.Bramble.Iso.isBramble_iff`,
  `PaperLib.SimpleGraph.Bramble.Iso.brambleNumber_eq`
* `PaperLib.SimpleGraph.Bramble.IsTreeDecomposition.exists_bag_isBrambleCover`,
  `PaperLib.SimpleGraph.Bramble.IsBramble.brambleOrder_le_treewidth_add_one`,
  `PaperLib.SimpleGraph.Bramble.brambleNumber_le_treewidth_add_one`,
  `PaperLib.SimpleGraph.Bramble.brambleNumber_sub_one_le_treewidth`,
  `PaperLib.SimpleGraph.Bramble.le_treewidth_of_isBramble`,
`PaperLib.SimpleGraph.Bramble.brambleLift`,
  `PaperLib.SimpleGraph.Bramble.IsMinorModel.isBramble_brambleLift`,
  `PaperLib.SimpleGraph.Bramble.IsMinor.brambleNumber_le`
* `PaperLib.SimpleGraph.Bramble.brambleNumber_bot`,
  `PaperLib.SimpleGraph.Bramble.brambleNumber_top`,
  `PaperLib.SimpleGraph.Bramble.brambleNumber_cycleGraph_five`,
  `PaperLib.SimpleGraph.Bramble.treewidth_cycleGraph_five`,
  `PaperLib.SimpleGraph.Bramble.brambleNumber_rectGridGraph_one`,
  `PaperLib.SimpleGraph.Bramble.brambleNumber_rectGridGraph_self`,
  `PaperLib.SimpleGraph.Bramble.le_treewidth_of_brambleOrder_eq`,
  `PaperLib.SimpleGraph.Bramble.treewidth_eq_brambleNumber_sub_one_iff_forall_hasTreewidthLe`,
  `PaperLib.SimpleGraph.Bramble.treewidth_eq_brambleNumber_sub_one_bot`,
  `PaperLib.SimpleGraph.Bramble.treewidth_eq_brambleNumber_sub_one_top`,
  `PaperLib.SimpleGraph.Bramble.treewidth_eq_brambleNumber_sub_one_cycleGraph_five`,
  `PaperLib.SimpleGraph.Bramble.treewidth_eq_brambleNumber_sub_one_rectGridGraph_self`
* `PaperLib.SimpleGraph.Bramble.vertexWeightSum`,
  `PaperLib.SimpleGraph.Bramble.IsWeightedBalancedSeparator`,
  `PaperLib.SimpleGraph.Bramble.IsTreeDecomposition.exists_bag_weighted_balanced`,
  `PaperLib.SimpleGraph.Bramble.exists_isWeightedBalancedSeparator_le_treewidth_add_one`,
  `PaperLib.SimpleGraph.Bramble.exists_nontrivial_isWeightedBalancedSeparator`,
  `PaperLib.SimpleGraph.Bramble.not_isWeightedBalancedSeparator_pathGraph_three_empty`
-/

public section

namespace PaperLib.SimpleGraph.Bramble

open _root_.SimpleGraph

/-! ### Minor and rectangular-grid helpers -/

section MinorAndGridHelpers

variable {W V : Type*}

/-- Vertex deletion $G - U = G[V \setminus U]$ (`G.induce Uᶜ`) yields a minor of `G`. -/
theorem isMinor_induce_compl (G : SimpleGraph V) (U : Set V) : IsMinor (G.induce Uᶜ) G :=
  isMinor_induce G Uᶜ

/-- When the pattern vertex type `W` is empty, any branch-set family `B : W → Set V` is a minor
model of `H` in `G`. -/
theorem isMinorModel_of_isEmpty [IsEmpty W] (H : SimpleGraph W) (G : SimpleGraph V)
    (B : W → Set V) : IsMinorModel H G B :=
  (isMinorModel_iff H G B).mpr
    ⟨fun w ↦ isEmptyElim w, fun w ↦ isEmptyElim w, fun w ↦ isEmptyElim w, fun w ↦ isEmptyElim w⟩

/-- Every simple graph `H` on an empty vertex type `W` is a minor of every simple graph `G`. -/
theorem IsMinor.of_isEmpty [IsEmpty W] (H : SimpleGraph W) (G : SimpleGraph V) : IsMinor H G :=
  (isMinor_iff H G).mpr ⟨fun w ↦ isEmptyElim w, isMinorModel_of_isEmpty H G _⟩

/-- Every simple graph `G` on `V` is a minor of the complete graph `(⊤ : SimpleGraph V)`. -/
theorem isMinor_top (G : SimpleGraph V) : IsMinor G (⊤ : SimpleGraph V) :=
  IsMinor.of_le le_top

/-- The single-vertex complete graph $K_1$ (`completeGraph (Fin 1)`) is a minor of every nonempty
simple graph `G`. -/
theorem isMinor_completeGraph_one [Nonempty V] (G : SimpleGraph V) :
    IsMinor (completeGraph (Fin 1)) G := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact IsMinor.of_injective_of_adj (f := fun _ ↦ v₀)
    (fun x y _ ↦ Subsingleton.elim x y)
    (fun x y hadj ↦ False.elim (hadj.ne (Subsingleton.elim x y)))

/-- The edge graph $K_2$ (`completeGraph (Fin 2)`) is a minor of `G` if and only if `G` has at
least one edge. -/
theorem isMinor_completeGraph_two_iff_exists_adj {G : SimpleGraph V} :
    IsMinor (completeGraph (Fin 2)) G ↔ ∃ u v : V, G.Adj u v := by
  constructor
  · intro hmin
    obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
    obtain ⟨x, -, y, -, hxy⟩ := hB.exists_adj (show (completeGraph (Fin 2)).Adj 0 1 by decide)
    exact ⟨x, y, hxy⟩
  · rintro ⟨u, v, hadj⟩
    let f : Fin 2 → V := fun | 0 => u | 1 => v
    have hfinj : Function.Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hadj.ne hij)
      · exact False.elim (hadj.ne hij.symm)
      · rfl
    refine IsMinor.of_injective_of_adj hfinj fun i j hne ↦ ?_
    fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · exact hadj
    · exact hadj.symm
    · exact False.elim (hne rfl)

/-- Every finite simple graph `H` on `W` is a minor of the complete graph $K_{\lvert W\rvert}$ on
`Fin (Nat.card W)`. -/
theorem isMinor_completeGraph_natCard [Finite W] (H : SimpleGraph W) :
    IsMinor H (completeGraph (Fin (Nat.card W))) := by
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  exact IsMinor.of_injective_of_adj e.injective fun _ _ hadj ↦ e.injective.ne hadj.ne

/-- If `G` excludes a finite simple graph `H` on `W` as a minor, then `G` excludes
$K_{\lvert W\rvert}$ (`completeGraph (Fin (Nat.card W))`) as a minor. -/
theorem not_isMinor_completeGraph_natCard_of_not_isMinor [Finite W] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : ¬ IsMinor H G) :
    ¬ IsMinor (completeGraph (Fin (Nat.card W))) G :=
  fun hK ↦ h ((isMinor_completeGraph_natCard H).trans hK)

/-- Monotonicity of rectangular grid graphs under the minor relation: if `m₁ ≤ m₂` and `n₁ ≤ n₂`,
then `Combinatorics.Grid.rectGridGraph m₁ n₁` is a minor of
`Combinatorics.Grid.rectGridGraph m₂ n₂`. -/
theorem rectGridGraph_isMinor_of_le {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    IsMinor (Combinatorics.Grid.rectGridGraph m₁ n₁) (Combinatorics.Grid.rectGridGraph m₂ n₂) := by
  let f : Fin m₁ × Fin n₁ → Fin m₂ × Fin n₂ := Prod.map (Fin.castLE hm) (Fin.castLE hn)
  have hf : Function.Injective f :=
    (Fin.castLE_injective hm).prodMap (Fin.castLE_injective hn)
  refine IsMinor.of_injective_of_adj hf fun u v hadj ↦ ?_
  simpa [f, Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def] using hadj

/-- The $1 \times 1$ rectangular grid graph is a minor of every nonempty simple graph `G`. -/
theorem isMinor_rectGridGraph_one [Nonempty V] (G : SimpleGraph V) :
    IsMinor (Combinatorics.Grid.rectGridGraph 1 1) G := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact IsMinor.of_injective_of_adj (f := fun _ ↦ v₀)
    (fun x y _ ↦ Subsingleton.elim x y)
    (fun x y hadj ↦ False.elim (hadj.ne (Subsingleton.elim x y)))

end MinorAndGridHelpers

/-! ### Bramble foundations: touching sets, brambles, hitting sets, order, and bramble number -/

section BrambleFoundations

variable {V W : Type*}

/-- Two vertex subsets `A, B ⊆ V` *touch* in `G` (`PaperLib.SimpleGraph.Bramble.Touches G A B`) if
either
they share a vertex (`(A ∩ B).Nonempty`) or some edge of `G` joins a vertex of `A` to a vertex of
`B`. -/
@[expose] def Touches (G : SimpleGraph V) (A B : Set V) : Prop :=
  (A ∩ B).Nonempty ∨ ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

/-- Definitional expansion of `PaperLib.SimpleGraph.Bramble.Touches`. -/
lemma touches_def (G : SimpleGraph V) (A B : Set V) :
    Touches G A B = ((A ∩ B).Nonempty ∨ ∃ x ∈ A, ∃ y ∈ B, G.Adj x y) := rfl

/-- Characterization of `PaperLib.SimpleGraph.Bramble.Touches`: `A` and `B` touch in `G` if and only
if
they intersect or are joined by an edge of `G`. -/
@[grind =]
lemma touches_iff {G : SimpleGraph V} {A B : Set V} :
    Touches G A B ↔ (A ∩ B).Nonempty ∨ ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := Iff.rfl

/-- Intersecting subsets touch in every graph. -/
theorem Touches.of_nonempty_inter {G : SimpleGraph V} {A B : Set V} (h : (A ∩ B).Nonempty) :
    Touches G A B :=
  Or.inl h

/-- Subsets joined by an edge of `G` touch in `G`. -/
theorem Touches.of_adj {G : SimpleGraph V} {A B : Set V} {x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (hadj : G.Adj x y) : Touches G A B :=
  Or.inr ⟨x, hx, y, hy, hadj⟩

/-- Symmetry of `PaperLib.SimpleGraph.Bramble.Touches`. -/
theorem Touches.symm {G : SimpleGraph V} {A B : Set V} (h : Touches G A B) : Touches G B A :=
  h.elim (fun ⟨v, hvA, hvB⟩ ↦ Or.inl ⟨v, hvB, hvA⟩)
    (fun ⟨x, hx, y, hy, hadj⟩ ↦ Or.inr ⟨y, hy, x, hx, hadj.symm⟩)

/-- Commutativity characterization of `PaperLib.SimpleGraph.Bramble.Touches`. -/
theorem touches_comm {G : SimpleGraph V} {A B : Set V} : Touches G A B ↔ Touches G B A :=
  ⟨Touches.symm, Touches.symm⟩

/-- Monotonicity of `PaperLib.SimpleGraph.Bramble.Touches` in both vertex subsets. -/
theorem Touches.mono {G : SimpleGraph V} {A₁ A₂ B₁ B₂ : Set V} (h : Touches G A₁ B₁)
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : Touches G A₂ B₂ :=
  h.elim (fun ⟨v, hvA, hvB⟩ ↦ Or.inl ⟨v, hA hvA, hB hvB⟩)
    (fun ⟨x, hx, y, hy, hadj⟩ ↦ Or.inr ⟨x, hA hx, y, hB hy, hadj⟩)

/-- Graph monotonicity of `PaperLib.SimpleGraph.Bramble.Touches`: if `G₁ ≤ G₂`, touching in `G₁`
implies
touching in `G₂`. -/
theorem Touches.mono_graph {G₁ G₂ : SimpleGraph V} {A B : Set V} (hle : G₁ ≤ G₂)
    (h : Touches G₁ A B) : Touches G₂ A B :=
  h.elim Or.inl (fun ⟨x, hx, y, hy, hadj⟩ ↦ Or.inr ⟨x, hx, y, hy, hle hadj⟩)

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.Bramble.Touches`. -/
theorem Iso.touches_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {A B : Set V} : Touches H (e '' A) (e '' B) ↔ Touches G A B := by
  constructor
  · rintro (⟨w, ⟨x, hxA, rfl⟩, ⟨y, hyB, hyx⟩⟩ | ⟨_, ⟨x, hxA, rfl⟩, _, ⟨y, hyB, rfl⟩, hadj⟩)
    · exact Or.inl ⟨x, hxA, e.injective hyx ▸ hyB⟩
    · exact Or.inr ⟨x, hxA, y, hyB, e.map_rel_iff.mp hadj⟩
  · rintro (⟨x, hxA, hxB⟩ | ⟨x, hxA, y, hyB, hadj⟩)
    · exact Or.inl ⟨e x, ⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
    · exact Or.inr ⟨e x, ⟨x, hxA, rfl⟩, e y, ⟨y, hyB, rfl⟩, e.map_rel_iff.mpr hadj⟩

/-- A collection `ℬ : Set (Set V)` is a *bramble* in `G` (`PaperLib.SimpleGraph.Bramble.IsBramble G
ℬ`) if
every member `B ∈ ℬ` induces a connected (hence nonempty) subgraph of `G` and any two members of
`ℬ` touch in `G`. -/
@[expose] def IsBramble (G : SimpleGraph V) (ℬ : Set (Set V)) : Prop :=
  (∀ B ∈ ℬ, (G.induce B).Connected) ∧ ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, Touches G B₁ B₂

/-- Definitional expansion of `PaperLib.SimpleGraph.Bramble.IsBramble`. -/
lemma isBramble_def (G : SimpleGraph V) (ℬ : Set (Set V)) :
    IsBramble G ℬ =
      ((∀ B ∈ ℬ, (G.induce B).Connected) ∧ ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, Touches G B₁ B₂) := rfl

/-- Characterization of `PaperLib.SimpleGraph.Bramble.IsBramble`: every member induces a connected
subgraph
of `G` and any two members touch in `G`. -/
@[grind =]
lemma isBramble_iff {G : SimpleGraph V} {ℬ : Set (Set V)} :
    IsBramble G ℬ ↔
      (∀ B ∈ ℬ, (G.induce B).Connected) ∧ ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, Touches G B₁ B₂ := Iff.rfl

/-- Every member of a bramble induces a connected subgraph of `G`. -/
theorem IsBramble.connected_of_mem {G : SimpleGraph V} {ℬ : Set (Set V)} (hℬ : IsBramble G ℬ)
    {B : Set V} (hB : B ∈ ℬ) : (G.induce B).Connected :=
  hℬ.1 B hB

/-- Every member of a bramble is nonempty. -/
theorem IsBramble.nonempty_of_mem {G : SimpleGraph V} {ℬ : Set (Set V)} (hℬ : IsBramble G ℬ)
    {B : Set V} (hB : B ∈ ℬ) : B.Nonempty :=
  let ⟨⟨v, hv⟩⟩ := (hℬ.connected_of_mem hB).nonempty
  ⟨v, hv⟩

/-- Any two members of a bramble touch in `G`. -/
theorem IsBramble.touches {G : SimpleGraph V} {ℬ : Set (Set V)} (hℬ : IsBramble G ℬ)
    {B₁ B₂ : Set V} (h₁ : B₁ ∈ ℬ) (h₂ : B₂ ∈ ℬ) : Touches G B₁ B₂ :=
  hℬ.2 B₁ h₁ B₂ h₂

/-- Explicit characterization of `PaperLib.SimpleGraph.Bramble.IsBramble` surfacing nonemptiness of
each
member. -/
theorem isBramble_iff_nonempty_and_connected {G : SimpleGraph V} {ℬ : Set (Set V)} :
    IsBramble G ℬ ↔
      (∀ B ∈ ℬ, B.Nonempty ∧ (G.induce B).Connected) ∧ ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, Touches G B₁ B₂ :=
  ⟨fun hℬ ↦ ⟨fun _ hB ↦ ⟨hℬ.nonempty_of_mem hB, hℬ.connected_of_mem hB⟩, hℬ.2⟩,
    fun ⟨hc, ht⟩ ↦ ⟨fun _ hB ↦ (hc _ hB).2, ht⟩⟩

/-- The empty collection `∅` is a bramble in every simple graph `G`. -/
theorem isBramble_empty (G : SimpleGraph V) : IsBramble G ∅ :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- For every vertex `v : V`, the singleton collection `{{v}}` is a bramble in `G`. -/
theorem isBramble_singleton_singleton (G : SimpleGraph V) (v : V) : IsBramble G {{v}} :=
  ⟨by rintro _ rfl; exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩,
   by rintro _ rfl _ rfl; exact Or.inl ⟨v, rfl, rfl⟩⟩

/-- Any subcollection of a bramble is a bramble. -/
theorem IsBramble.subset {G : SimpleGraph V} {ℬ₁ ℬ₂ : Set (Set V)} (hℬ₂ : IsBramble G ℬ₂)
    (hsub : ℬ₁ ⊆ ℬ₂) : IsBramble G ℬ₁ :=
  ⟨fun _ hB ↦ hℬ₂.connected_of_mem (hsub hB),
   fun _ h₁ _ h₂ ↦ hℬ₂.touches (hsub h₁) (hsub h₂)⟩

/-- Spanning-subgraph monotonicity: if `G₁ ≤ G₂`, every bramble in `G₁` is a bramble in `G₂`. -/
theorem IsBramble.mono {G₁ G₂ : SimpleGraph V} {ℬ : Set (Set V)} (hle : G₁ ≤ G₂)
    (hℬ : IsBramble G₁ ℬ) : IsBramble G₂ ℬ := by
  refine ⟨fun B hB ↦ ?_, fun B₁ h₁ B₂ h₂ ↦ (hℬ.touches h₁ h₂).mono_graph hle⟩
  have hconn := hℬ.connected_of_mem hB
  let ι : G₁.induce B →g G₂.induce B := { toFun := id, map_rel' := fun hadj ↦ hle hadj }
  exact (connected_iff _).mpr ⟨fun a b ↦ (hconn.preconnected a b).map ι, hconn.nonempty⟩

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.Bramble.IsBramble`. -/
theorem Iso.isBramble_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {ℬ : Set (Set V)} : IsBramble G ℬ ↔ IsBramble H (Set.image e '' ℬ) := by
  have hind (B : Set V) : (G.induce B).Connected ↔ (H.induce (e '' B)).Connected := by
    let φ : G.induce B ≃g H.induce (e '' B) :=
      { toEquiv := Equiv.Set.image e B e.injective
        map_rel_iff' := e.map_rel_iff }
    exact φ.connected_iff
  constructor
  · intro hℬ
    refine ⟨?_, ?_⟩
    · rintro _ ⟨B, hB, rfl⟩
      exact (hind B).mp (hℬ.connected_of_mem hB)
    · rintro _ ⟨B₁, h₁, rfl⟩ _ ⟨B₂, h₂, rfl⟩
      exact (Iso.touches_image_iff e).mpr (hℬ.touches h₁ h₂)
  · intro hℬ
    refine ⟨fun B hB ↦ (hind B).mpr (hℬ.connected_of_mem ⟨B, hB, rfl⟩), fun B₁ h₁ B₂ h₂ ↦ ?_⟩
    exact (Iso.touches_image_iff e).mp (hℬ.touches ⟨B₁, h₁, rfl⟩ ⟨B₂, h₂, rfl⟩)

/-- A vertex subset `S : Set V` is a *hitting set* (or *cover*) of a family `ℬ : Set (Set V)`
(`PaperLib.SimpleGraph.Bramble.IsBrambleCover ℬ S`) if `S` meets every member `B ∈ ℬ`. -/
@[expose] def IsBrambleCover (ℬ : Set (Set V)) (S : Set V) : Prop :=
  ∀ B ∈ ℬ, (S ∩ B).Nonempty

/-- Definitional expansion of `PaperLib.SimpleGraph.Bramble.IsBrambleCover`. -/
lemma isBrambleCover_def (ℬ : Set (Set V)) (S : Set V) :
    IsBrambleCover ℬ S = ∀ B ∈ ℬ, (S ∩ B).Nonempty := rfl

/-- Characterization of `PaperLib.SimpleGraph.Bramble.IsBrambleCover`: `S` covers `ℬ` if and only if
`S`
meets every member `B ∈ ℬ`. -/
@[grind =]
lemma isBrambleCover_iff {ℬ : Set (Set V)} {S : Set V} :
    IsBrambleCover ℬ S ↔ ∀ B ∈ ℬ, (S ∩ B).Nonempty := Iff.rfl

/-- Enlarging a hitting set preserves `PaperLib.SimpleGraph.Bramble.IsBrambleCover`. -/
theorem IsBrambleCover.mono {ℬ : Set (Set V)} {S₁ S₂ : Set V} (h : IsBrambleCover ℬ S₁)
    (hsub : S₁ ⊆ S₂) : IsBrambleCover ℬ S₂ :=
  fun B hB ↦ let ⟨v, hvS, hvB⟩ := h B hB; ⟨v, hsub hvS, hvB⟩

/-- Restricting a family preserves `PaperLib.SimpleGraph.Bramble.IsBrambleCover`. -/
theorem IsBrambleCover.anti {ℬ₁ ℬ₂ : Set (Set V)} {S : Set V} (h : IsBrambleCover ℬ₂ S)
    (hsub : ℬ₁ ⊆ ℬ₂) : IsBrambleCover ℬ₁ S :=
  fun B hB ↦ h B (hsub hB)

/-- Every subset `S` hits the empty family `∅`. -/
theorem isBrambleCover_empty (S : Set V) : IsBrambleCover (∅ : Set (Set V)) S :=
  fun _ h ↦ h.elim

/-- The full vertex set `Set.univ` hits every bramble `ℬ` in `G`. -/
theorem IsBramble.isBrambleCover_univ {G : SimpleGraph V} {ℬ : Set (Set V)} (hℬ : IsBramble G ℬ) :
    IsBrambleCover ℬ Set.univ :=
  fun _ hB ↦ let ⟨v, hv⟩ := hℬ.nonempty_of_mem hB; ⟨v, Set.mem_univ v, hv⟩

/-- Separation example on `Fin 2` for `PaperLib.SimpleGraph.Bramble.IsBrambleCover`: for the
singleton
bramble `{{0}, {1}}` of `completeGraph (Fin 2)`, `Set.univ` is a hitting set while `{0}` is not. -/
theorem exists_nontrivial_isBrambleCover_and_not :
    IsBramble (completeGraph (Fin 2)) ({{(0 : Fin 2)}, {1}}) ∧
      IsBrambleCover ({{(0 : Fin 2)}, {1}}) Set.univ ∧
      ¬ IsBrambleCover ({{(0 : Fin 2)}, {1}}) {0} := by
  have hℬ : IsBramble (completeGraph (Fin 2)) ({{(0 : Fin 2)}, {1}}) := by
    refine ⟨?_, ?_⟩
    · rintro B (rfl | rfl)
      · exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨0, rfl⟩⟩⟩
      · exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨1, rfl⟩⟩⟩
    · rintro B₁ (rfl | rfl) B₂ (rfl | rfl)
      · exact Or.inl ⟨0, rfl, rfl⟩
      · exact Or.inr ⟨0, rfl, 1, rfl, by decide⟩
      · exact Or.inr ⟨1, rfl, 0, rfl, by decide⟩
      · exact Or.inl ⟨1, rfl, rfl⟩
  refine ⟨hℬ, hℬ.isBrambleCover_univ, fun hcov ↦ ?_⟩
  obtain ⟨v, hv0, hv1⟩ := hcov {1} (Or.inr rfl)
  rw [Set.mem_singleton_iff] at hv0 hv1
  exact absurd (hv0.symm.trans hv1) (by decide)

/-- Bijection invariance of `PaperLib.SimpleGraph.Bramble.IsBrambleCover`. -/
theorem isBrambleCover_image_equiv_iff (e : V ≃ W) {ℬ : Set (Set V)} {S : Set V} :
    IsBrambleCover (Set.image e '' ℬ) (e '' S) ↔ IsBrambleCover ℬ S := by
  constructor
  · intro h B hB
    obtain ⟨_, ⟨x, hxS, rfl⟩, ⟨y, hyB, hyx⟩⟩ := h (e '' B) ⟨B, hB, rfl⟩
    exact ⟨x, hxS, e.injective hyx ▸ hyB⟩
  · rintro h _ ⟨B, hB, rfl⟩
    obtain ⟨x, hxS, hxB⟩ := h B hB
    exact ⟨e x, ⟨x, hxS, rfl⟩, ⟨x, hxB, rfl⟩⟩

/-- The *order* `PaperLib.SimpleGraph.Bramble.brambleOrder ℬ` of a family `ℬ : Set (Set V)` is the
minimum cardinality `S.ncard` of a finite hitting set `S` of `ℬ` (or `0` when no finite hitting
set exists). -/
@[expose] noncomputable def brambleOrder (ℬ : Set (Set V)) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ IsBrambleCover ℬ S ∧ S.ncard = k}

/-- Definitional expansion of `PaperLib.SimpleGraph.Bramble.brambleOrder`. -/
lemma brambleOrder_def (ℬ : Set (Set V)) :
    brambleOrder ℬ =
      sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ IsBrambleCover ℬ S ∧ S.ncard = k} := rfl

/-- Any finite hitting set `S` of `ℬ` yields the upper bound `brambleOrder ℬ ≤ S.ncard`. -/
theorem IsBrambleCover.brambleOrder_le_ncard_of_finite {ℬ : Set (Set V)} {S : Set V}
    (hS : IsBrambleCover ℬ S) (hfin : S.Finite) : brambleOrder ℬ ≤ S.ncard :=
  Nat.sInf_le ⟨S, hfin, hS, rfl⟩

/-- Any hitting set `S` of `ℬ` on a finite vertex type `V` yields the upper bound
`brambleOrder ℬ ≤ S.ncard`. -/
theorem IsBrambleCover.brambleOrder_le_ncard [Finite V] {ℬ : Set (Set V)} {S : Set V}
    (hS : IsBrambleCover ℬ S) : brambleOrder ℬ ≤ S.ncard :=
  hS.brambleOrder_le_ncard_of_finite (Set.toFinite S)

/-- Any family `ℬ` of nonempty subsets on a finite vertex type `V` admits a hitting set `S` of
cardinality `brambleOrder ℬ`. -/
theorem exists_isBrambleCover_ncard_eq [Finite V] {ℬ : Set (Set V)}
    (hne : ∀ B ∈ ℬ, B.Nonempty) :
    ∃ S : Set V, IsBrambleCover ℬ S ∧ S.ncard = brambleOrder ℬ := by
  obtain ⟨S, -, hS, hcard⟩ :=
    Nat.sInf_mem (s := {k : ℕ | ∃ S : Set V, S.Finite ∧ IsBrambleCover ℬ S ∧ S.ncard = k})
      ⟨(Set.univ : Set V).ncard, Set.univ, Set.toFinite Set.univ,
        fun B hB ↦ let ⟨v, hv⟩ := hne B hB; ⟨v, Set.mem_univ v, hv⟩, rfl⟩
  exact ⟨S, hS, hcard⟩

/-- Every bramble `ℬ` on a finite vertex type `V` admits an optimal hitting set of cardinality
`brambleOrder ℬ`. -/
theorem IsBramble.exists_isBrambleCover_ncard_eq [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) : ∃ S : Set V, IsBrambleCover ℬ S ∧ S.ncard = brambleOrder ℬ :=
  _root_.PaperLib.SimpleGraph.Bramble.exists_isBrambleCover_ncard_eq
    fun _ hB ↦ hℬ.nonempty_of_mem hB

/-- Characterization of `brambleOrder ℬ ≤ k` via existence of a hitting set of cardinality at most
`k`. -/
theorem brambleOrder_le_iff [Finite V] {ℬ : Set (Set V)} (hne : ∀ B ∈ ℬ, B.Nonempty) {k : ℕ} :
    brambleOrder ℬ ≤ k ↔ ∃ S : Set V, IsBrambleCover ℬ S ∧ S.ncard ≤ k :=
  ⟨fun hle ↦ let ⟨S, hS, hcard⟩ := exists_isBrambleCover_ncard_eq hne; ⟨S, hS, hcard ▸ hle⟩,
   fun ⟨_, hS, hcard⟩ ↦ hS.brambleOrder_le_ncard.trans hcard⟩

/-- The empty collection `∅` has bramble order `0`. -/
@[simp, grind =]
theorem brambleOrder_empty : brambleOrder (∅ : Set (Set V)) = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using
      (isBrambleCover_empty (∅ : Set V)).brambleOrder_le_ncard_of_finite Set.finite_empty

/-- Every nonempty bramble `ℬ` on a finite vertex type `V` has hitting order at least `1`. -/
theorem IsBramble.one_le_brambleOrder [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) (hne : ℬ.Nonempty) : 1 ≤ brambleOrder ℬ := by
  obtain ⟨B, hB⟩ := hne
  obtain ⟨S, hS, hcard⟩ := hℬ.exists_isBrambleCover_ncard_eq
  rw [← hcard]
  obtain ⟨x, hxS, -⟩ := hS B hB
  exact (Set.ncard_pos (Set.toFinite S)).mpr ⟨x, hxS⟩

/-- For every vertex `v` of a type `V`, the singleton bramble `{{v}}` has order `1`. -/
@[simp, grind =]
theorem brambleOrder_singleton_singleton (v : V) :
    brambleOrder ({{v}} : Set (Set V)) = 1 := by
  have hcov : IsBrambleCover ({{v}} : Set (Set V)) {v} := by rintro _ rfl; exact ⟨v, rfl, rfl⟩
  refine le_antisymm
    (by simpa using hcov.brambleOrder_le_ncard_of_finite (Set.finite_singleton v)) ?_
  rw [brambleOrder_def]
  refine le_csInf ⟨1, {v}, Set.finite_singleton v, hcov, Set.ncard_singleton v⟩ ?_
  rintro k ⟨S, hSfin, hS, rfl⟩
  obtain ⟨x, hxS, -⟩ := hS {v} rfl
  exact (Set.ncard_pos hSfin).mpr ⟨x, hxS⟩

/-- Every bramble `ℬ` on a finite vertex type `V` has order at most `Nat.card V`. -/
theorem IsBramble.brambleOrder_le_natCard [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) : brambleOrder ℬ ≤ Nat.card V := by
  simpa using hℬ.isBrambleCover_univ.brambleOrder_le_ncard

/-- Monotonicity of `PaperLib.SimpleGraph.Bramble.brambleOrder` with respect to bramble inclusion.
-/
theorem IsBramble.brambleOrder_mono [Finite V] {G : SimpleGraph V} {ℬ₁ ℬ₂ : Set (Set V)}
    (hℬ₂ : IsBramble G ℬ₂) (hsub : ℬ₁ ⊆ ℬ₂) : brambleOrder ℬ₁ ≤ brambleOrder ℬ₂ := by
  obtain ⟨S, hS, hcard⟩ := hℬ₂.exists_isBrambleCover_ncard_eq
  exact hcard ▸ (hS.anti hsub).brambleOrder_le_ncard

/-- Bijection invariance of `PaperLib.SimpleGraph.Bramble.brambleOrder`. -/
theorem brambleOrder_image_equiv (e : V ≃ W) (ℬ : Set (Set V)) :
    brambleOrder (Set.image e '' ℬ) = brambleOrder ℬ := by
  rw [brambleOrder_def, brambleOrder_def]
  congr 1
  ext k
  constructor
  · rintro ⟨T, hTfin, hT, rfl⟩
    refine ⟨e.symm '' T, hTfin.image e.symm, ?_, Set.ncard_image_of_injective T e.symm.injective⟩
    have himg : e '' (e.symm '' T) = T := by
      ext w; simp
    exact (isBrambleCover_image_equiv_iff e).mp (himg.symm ▸ hT)
  · rintro ⟨S, hSfin, hS, rfl⟩
    exact ⟨e '' S, hSfin.image e, (isBrambleCover_image_equiv_iff e).mpr hS,
      Set.ncard_image_of_injective S e.injective⟩

/-- The *bramble number* `PaperLib.SimpleGraph.Bramble.brambleNumber G` of a simple graph `G` is the
supremum of `brambleOrder ℬ` over all brambles `ℬ` in `G`. -/
@[expose] noncomputable def brambleNumber (G : SimpleGraph V) : ℕ :=
  sSup (brambleOrder '' {ℬ : Set (Set V) | IsBramble G ℬ})

/-- Definitional expansion of `PaperLib.SimpleGraph.Bramble.brambleNumber`. -/
lemma brambleNumber_def (G : SimpleGraph V) :
    brambleNumber G = sSup (brambleOrder '' {ℬ : Set (Set V) | IsBramble G ℬ}) := rfl

private lemma bddAbove_brambleOrder_image [Finite V] (G : SimpleGraph V) :
    BddAbove (brambleOrder '' {ℬ : Set (Set V) | IsBramble G ℬ}) :=
  ⟨Nat.card V, by rintro _ ⟨ℬ, hℬ, rfl⟩; exact hℬ.brambleOrder_le_natCard⟩

/-- Every bramble `ℬ` in a finite simple graph `G` satisfies
`brambleOrder ℬ ≤ brambleNumber G`. -/
theorem IsBramble.brambleOrder_le_brambleNumber [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) : brambleOrder ℬ ≤ brambleNumber G :=
  le_csSup (bddAbove_brambleOrder_image G) ⟨ℬ, hℬ, rfl⟩

/-- Characterization of `brambleNumber G ≤ k`: every bramble in `G` has order at most `k`. -/
theorem brambleNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    brambleNumber G ≤ k ↔ ∀ ℬ : Set (Set V), IsBramble G ℬ → brambleOrder ℬ ≤ k :=
  ⟨fun h _ hℬ ↦ hℬ.brambleOrder_le_brambleNumber.trans h,
   fun h ↦ csSup_le ⟨brambleOrder (∅ : Set (Set V)), ∅, isBramble_empty G, rfl⟩
     (by rintro _ ⟨ℬ, hℬ, rfl⟩; exact h ℬ hℬ)⟩

/-- Every finite simple graph `G` satisfies `brambleNumber G ≤ Nat.card V`. -/
theorem brambleNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    brambleNumber G ≤ Nat.card V :=
  brambleNumber_le_iff.mpr fun _ hℬ ↦ hℬ.brambleOrder_le_natCard

/-- Every nonempty finite simple graph `G` satisfies `1 ≤ brambleNumber G`. -/
theorem one_le_brambleNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ brambleNumber G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (brambleOrder_singleton_singleton v) ▸
    (isBramble_singleton_singleton G v).brambleOrder_le_brambleNumber

/-- Every finite simple graph `G` admits a bramble attaining `brambleNumber G`. -/
theorem exists_isBramble_brambleOrder_eq_brambleNumber [Finite V] (G : SimpleGraph V) :
    ∃ ℬ : Set (Set V), IsBramble G ℬ ∧ brambleOrder ℬ = brambleNumber G :=
  Nat.sSup_mem (s := brambleOrder '' {ℬ : Set (Set V) | IsBramble G ℬ})
    ⟨brambleOrder (∅ : Set (Set V)), ∅, isBramble_empty G, rfl⟩
    (bddAbove_brambleOrder_image G)

/-- Spanning-subgraph monotonicity: if `G₁ ≤ G₂`, then `brambleNumber G₁ ≤ brambleNumber G₂`. -/
theorem brambleNumber_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    brambleNumber G₁ ≤ brambleNumber G₂ :=
  brambleNumber_le_iff.mpr fun _ hℬ ↦ (hℬ.mono hle).brambleOrder_le_brambleNumber

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.Bramble.brambleNumber`. -/
theorem Iso.brambleNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : brambleNumber G = brambleNumber H := by
  refine le_antisymm ?_ ?_
  · refine brambleNumber_le_iff.mpr fun ℬ hℬ ↦ ?_
    rw [← brambleOrder_image_equiv e.toEquiv ℬ]
    exact ((Iso.isBramble_iff e).mp hℬ).brambleOrder_le_brambleNumber
  · refine brambleNumber_le_iff.mpr fun ℬ hℬ ↦ ?_
    rw [← brambleOrder_image_equiv e.symm.toEquiv ℬ]
    exact ((Iso.isBramble_iff e.symm).mp hℬ).brambleOrder_le_brambleNumber

/-- Negative example on `Fin 2`: disjoint singletons in the edgeless graph `(⊥ : SimpleGraph
(Fin 2))` do not form a bramble. -/
theorem not_isBramble_bot_fin2_pair :
    ¬ IsBramble (⊥ : SimpleGraph (Fin 2)) {{(0 : Fin 2)}, {(1 : Fin 2)}} := by
  intro hℬ
  rcases hℬ.touches (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) with
    ⟨v, hv0, hv1⟩ | ⟨_, _, _, _, hadj⟩
  · exact absurd (hv0.symm.trans hv1) (by decide)
  · exact hadj

end BrambleFoundations

/-! ### Weak bramble duality and minor lifting -/

section WeakDualityAndMinorLifting

variable {W V I : Type*}

/-- Every tree decomposition `(T, X)` of `G` contains a bag `X t` hitting every member of any
finite bramble `ℬ` in `G`. -/
theorem IsTreeDecomposition.exists_bag_isBrambleCover {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) (hfin : ℬ.Finite) :
    ∃ t : I, IsBrambleCover ℬ (X t) := by
  have : Finite ℬ := hfin.to_subtype
  obtain ⟨t, ht⟩ := hTD.isTree.iInter_nonempty_of_preconnected
    (F := fun B : ℬ ↦ bagFiber X B.1)
    (fun B ↦ (hTD.connected_bagFiber (hℬ.connected_of_mem B.2)).preconnected)
    (fun B₁ B₂ ↦ hTD.bagFiber_inter_nonempty (hℬ.touches B₁.2 B₂.2))
  exact ⟨t, fun B hB ↦ Set.mem_iInter.mp ht ⟨B, hB⟩⟩

/-- Every bramble `ℬ` in a finite simple graph `G` satisfies `brambleOrder ℬ ≤ G.treewidth + 1`. -/
theorem IsBramble.brambleOrder_le_treewidth_add_one [Finite V] {G : SimpleGraph V}
    {ℬ : Set (Set V)} (hℬ : IsBramble G ℬ) : brambleOrder ℬ ≤ G.treewidth + 1 := by
  obtain ⟨_, _, X, hTD, hbags⟩ := G.hasTreewidthLe_treewidth
  obtain ⟨t, ht⟩ := IsTreeDecomposition.exists_bag_isBrambleCover hTD hℬ (Set.toFinite ℬ)
  exact ht.brambleOrder_le_ncard.trans (hbags t).2

/-- **Weak Seymour–Thomas Bramble Duality**: for every finite simple graph `G`,
`brambleNumber G ≤ G.treewidth + 1`. -/
theorem brambleNumber_le_treewidth_add_one [Finite V] (G : SimpleGraph V) :
    brambleNumber G ≤ G.treewidth + 1 :=
  brambleNumber_le_iff.mpr fun _ hℬ ↦ hℬ.brambleOrder_le_treewidth_add_one

/-- Weak duality in subtraction form: `brambleNumber G - 1 ≤ G.treewidth`. -/
theorem brambleNumber_sub_one_le_treewidth [Finite V] (G : SimpleGraph V) :
    brambleNumber G - 1 ≤ G.treewidth :=
  Nat.sub_le_iff_le_add.mpr (brambleNumber_le_treewidth_add_one G)

/-- Every bramble `ℬ` in a finite simple graph `G` certifies `brambleOrder ℬ - 1 ≤ G.treewidth`. -/
theorem le_treewidth_of_isBramble [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) : brambleOrder ℬ - 1 ≤ G.treewidth :=
  Nat.sub_le_iff_le_add.mpr hℬ.brambleOrder_le_treewidth_add_one

/-- Lift of a bramble (or vertex-subset family) `ℬ` on `W` along a branch-set map `M : W → Set V`:
each `A ∈ ℬ` maps to the union `⋃ w ∈ A, M w`. -/
@[expose] def brambleLift (M : W → Set V) (ℬ : Set (Set W)) : Set (Set V) :=
  (fun A ↦ ⋃ w ∈ A, M w) '' ℬ

/-- Definitional expansion of `PaperLib.SimpleGraph.Bramble.brambleLift`. -/
lemma brambleLift_def (M : W → Set V) (ℬ : Set (Set W)) :
    brambleLift M ℬ = (fun A ↦ ⋃ w ∈ A, M w) '' ℬ := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.Bramble.brambleLift`: a set `S : Set V`
belongs
to `brambleLift M ℬ` if and only if it is the union `⋃ w ∈ A, M w` for some `A ∈ ℬ`. -/
@[grind =]
lemma mem_brambleLift_iff {M : W → Set V} {ℬ : Set (Set W)} {S : Set V} :
    S ∈ brambleLift M ℬ ↔ ∃ A ∈ ℬ, (⋃ w ∈ A, M w) = S := Iff.rfl

/-- Lifting a bramble `ℬ` in `H` along a minor model `M` of `H` in `G` produces a bramble
`brambleLift M ℬ` in `G`. -/
theorem IsMinorModel.isBramble_brambleLift {H : SimpleGraph W} {G : SimpleGraph V}
    {M : W → Set V} (hM : IsMinorModel H G M) {ℬ : Set (Set W)} (hℬ : IsBramble H ℬ) :
    IsBramble G (brambleLift M ℬ) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact hM.connected_biUnion (hℬ.connected_of_mem hA)
  · rintro _ ⟨A₁, h₁, rfl⟩ _ ⟨A₂, h₂, rfl⟩
    rcases hℬ.touches h₁ h₂ with ⟨w, hw₁, hw₂⟩ | ⟨u, hu₁, v, hv₂, hadj⟩
    · obtain ⟨x, hx⟩ := hM.nonempty w
      exact Or.inl ⟨x, Set.mem_biUnion hw₁ hx, Set.mem_biUnion hw₂ hx⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hM.exists_adj hadj
      exact Or.inr ⟨x, Set.mem_biUnion hu₁ hx, y, Set.mem_biUnion hv₂ hy, hxy⟩

/-- Lifting a bramble along a minor model does not decrease its hitting order:
`brambleOrder ℬ ≤ brambleOrder (brambleLift M ℬ)`. -/
theorem IsMinorModel.brambleOrder_le_brambleLift [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {M : W → Set V} (hM : IsMinorModel H G M)
    {ℬ : Set (Set W)} (hℬ : IsBramble H ℬ) :
    brambleOrder ℬ ≤ brambleOrder (brambleLift M ℬ) := by
  classical
  obtain ⟨S, hS, hcard⟩ := (IsMinorModel.isBramble_brambleLift hM hℬ).exists_isBrambleCover_ncard_eq
  let S₀ : Set W := {w : W | (S ∩ M w).Nonempty}
  have hcov₀ : IsBrambleCover ℬ S₀ := by
    intro A hA
    obtain ⟨x, hxS, hxU⟩ := hS (⋃ w ∈ A, M w) ⟨A, hA, rfl⟩
    obtain ⟨w, hwA, hxw⟩ := Set.mem_iUnion₂.mp hxU
    exact ⟨w, ⟨x, hxS, hxw⟩, hwA⟩
  let pick : W → V := fun w ↦
    if hw : (S ∩ M w).Nonempty then hw.some else (hM.nonempty w).some
  have hpick_eq {w : W} (hw : (S ∩ M w).Nonempty) : pick w = hw.some := by
    simp only [pick, hw, ↓reduceDIte]
  have hmaps : ∀ w ∈ S₀, pick w ∈ S := fun w hw ↦ by
    rw [hpick_eq hw]; exact hw.some_mem.1
  have hinj : Set.InjOn pick S₀ := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    by_contra hne
    have h1 : pick w₁ ∈ M w₁ := by rw [hpick_eq hw₁]; exact hw₁.some_mem.2
    have h2 : pick w₁ ∈ M w₂ := by rw [heq, hpick_eq hw₂]; exact hw₂.some_mem.2
    exact Set.disjoint_left.mp (hM.disjoint hne) h1 h2
  have hle : S₀.ncard ≤ S.ncard := Set.ncard_le_ncard_of_injOn pick hmaps hinj (Set.toFinite S)
  exact hcov₀.brambleOrder_le_ncard.trans (hcard ▸ hle)

/-- Minor monotonicity of `PaperLib.SimpleGraph.Bramble.brambleNumber`: if `IsMinor H G`, then
`brambleNumber H ≤ brambleNumber G`. -/
theorem IsMinor.brambleNumber_le [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (hHG : IsMinor H G) : brambleNumber H ≤ brambleNumber G := by
  obtain ⟨M, hM⟩ := (isMinor_iff H G).mp hHG
  exact brambleNumber_le_iff.mpr fun _ hℬ ↦
    (IsMinorModel.brambleOrder_le_brambleLift hM hℬ).trans
      (IsMinorModel.isBramble_brambleLift hM hℬ).brambleOrder_le_brambleNumber

end WeakDualityAndMinorLifting

/-! ### Exact bramble numbers -/

section ExactBrambleNumbers

variable {V : Type*}

/-- Every edgeless nonempty finite simple graph `(⊥ : SimpleGraph V)` has bramble number `1`. -/
@[simp, grind =]
theorem brambleNumber_bot [Finite V] [Nonempty V] : brambleNumber (⊥ : SimpleGraph V) = 1 :=
  le_antisymm
    (by simpa [treewidth_bot] using brambleNumber_le_treewidth_add_one (⊥ : SimpleGraph V))
    (one_le_brambleNumber (⊥ : SimpleGraph V))

/-- Every finite complete graph `(⊤ : SimpleGraph V)` has bramble number `Nat.card V`. -/
@[simp, grind =]
theorem brambleNumber_top [Finite V] : brambleNumber (⊤ : SimpleGraph V) = Nat.card V := by
  refine le_antisymm (brambleNumber_le_natCard (⊤ : SimpleGraph V)) ?_
  let ℬ : Set (Set V) := {B | ∃ v : V, B = {v}}
  have hℬ : IsBramble (⊤ : SimpleGraph V) ℬ := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      by_cases huv : u = v
      · subst huv; exact Or.inl ⟨u, rfl, rfl⟩
      · exact Or.inr ⟨u, rfl, v, rfl, huv⟩
  obtain ⟨S, hS, hcard⟩ := hℬ.exists_isBrambleCover_ncard_eq
  have hS_univ : S = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    obtain ⟨w, hwS, hwv⟩ := hS {v} ⟨v, rfl⟩
    exact Set.mem_singleton_iff.mp hwv ▸ hwS
  have hord : Nat.card V = brambleOrder ℬ := by
    rw [← hcard, hS_univ, Set.ncard_univ]
  exact hord ▸ hℬ.brambleOrder_le_brambleNumber

private lemma three_le_brambleNumber_cycleGraph_five : 3 ≤ brambleNumber (cycleGraph 5) := by
  let ℬ : Set (Set (Fin 5)) := {B | ∃ i : Fin 5, B = {i, i + 1}}
  have hadj_step : ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) := by decide
  have hℬ : IsBramble (cycleGraph 5) ℬ := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      rw [connected_iff]
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨i, Set.mem_insert _ _⟩⟩⟩
      have he : ((cycleGraph 5).induce {i, i + 1}).Adj
          ⟨i, Set.mem_insert _ _⟩ ⟨i + 1, Set.mem_insert_of_mem _ rfl⟩ := hadj_step i
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact .refl _
      · exact he.reachable
      · exact he.symm.reachable
      · exact .refl _
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      obtain ⟨d, rfl⟩ : ∃ d : Fin 5, j = i + d := ⟨j - i, by abel⟩
      fin_cases d
      · exact Or.inl ⟨i, Set.mem_insert _ _, by simp⟩
      · exact Or.inl ⟨i + 1, Set.mem_insert_of_mem _ rfl, Set.mem_insert _ _⟩
      · refine Or.inr ⟨i + 1, Set.mem_insert_of_mem _ rfl, i + 2, Set.mem_insert _ _, ?_⟩
        simpa [add_assoc] using hadj_step (i + 1)
      · refine Or.inr ⟨i, Set.mem_insert _ _, i + 4, Set.mem_insert_of_mem _ ?_, ?_⟩
        · change i + 4 = i + 3 + 1
          rw [add_assoc]
          rfl
        · have h4 : (cycleGraph 5).Adj (i + 4) (i + 4 + 1) := hadj_step (i + 4)
          have heq : i + 4 + 1 = i := by
            have : (4 : Fin 5) + 1 = 0 := by decide
            rw [add_assoc, this, add_zero]
          rw [heq] at h4
          exact h4.symm
      · refine Or.inl ⟨i, Set.mem_insert _ _, Set.mem_insert_of_mem _ ?_⟩
        change i = i + 4 + 1
        have : (4 : Fin 5) + 1 = 0 := by decide
        rw [add_assoc, this, add_zero]
  obtain ⟨S, hS, hcard⟩ := hℬ.exists_isBrambleCover_ncard_eq
  have hge : 3 ≤ brambleOrder ℬ := by
    by_contra hlt
    have hle2 : S.ncard ≤ 2 := by omega
    let s : Finset (Fin 5) := (Set.toFinite S).toFinset
    have hscard : s.card ≤ 2 := by
      have : s.card = S.ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      omega
    have hpair : ∃ a b : Fin 5, ∀ x ∈ s, x = a ∨ x = b := by
      rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h0 | h1 | h2
      · rw [Finset.card_eq_zero.mp h0]
        exact ⟨0, 0, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [ha]
        exact ⟨a, a, fun x hx ↦ Or.inl (Finset.mem_singleton.mp hx)⟩
      · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
        rw [hab]
        exact ⟨a, b, fun x hx ↦ Finset.mem_insert.mp hx |>.imp id Finset.mem_singleton.mp⟩
    obtain ⟨a, b, hab⟩ := hpair
    have hmiss : ∀ u v : Fin 5, ∃ i : Fin 5, i ≠ u ∧ i ≠ v ∧ i + 1 ≠ u ∧ i + 1 ≠ v := by decide
    obtain ⟨i, hiu, hiv, hi1u, hi1v⟩ := hmiss a b
    obtain ⟨x, hxS, hxi⟩ := hS {i, i + 1} ⟨i, rfl⟩
    have hxs : x ∈ s := (Set.toFinite S).mem_toFinset.mpr hxS
    rcases hab x hxs with rfl | rfl <;> rcases hxi with h1 | h2
    · exact hiu h1.symm
    · exact hi1u (Set.mem_singleton_iff.mp h2).symm
    · exact hiv h1.symm
    · exact hi1v (Set.mem_singleton_iff.mp h2).symm
  exact hge.trans hℬ.brambleOrder_le_brambleNumber

private lemma treewidth_cycleGraph_five_le_two : (cycleGraph 5).treewidth ≤ 2 := by
  rw [treewidth_le_iff_hasTreewidthLe]
  let X : Fin 3 → Set (Fin 5) := fun
    | 0 => {0, 1, 2}
    | 1 => {0, 2, 3}
    | 2 => {0, 3, 4}
  have hadj01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have hadj12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have htree : (pathGraph 3).IsTree := by
    refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩, isAcyclic_pathGraph 3⟩
    have to0 : ∀ t : Fin 3, (pathGraph 3).Reachable 0 t := fun t ↦ by
      fin_cases t
      · exact .refl _
      · exact hadj01.reachable
      · exact hadj01.reachable.trans hadj12.reachable
    exact (to0 a).symm.trans (to0 b)
  refine ⟨3, pathGraph 3, X, ⟨htree, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases v
    · exact ⟨0, by simp [X]⟩
    · exact ⟨0, by simp [X]⟩
    · exact ⟨0, by simp [X]⟩
    · exact ⟨1, by simp [X]⟩
    · exact ⟨2, by simp [X]⟩
  · intro u v hadj
    fin_cases u <;> fin_cases v <;> dsimp only at hadj ⊢
    all_goals first
      | (refine ⟨0, ?_, ?_⟩ <;> (simp [X]; done))
      | (refine ⟨1, ?_, ?_⟩ <;> (simp [X]; done))
      | (refine ⟨2, ?_, ?_⟩ <;> (simp [X]; done))
      | exact absurd hadj (by decide)
  · intro v
    fin_cases v
    · have to0 : ∀ t : {t : Fin 3 | (0 : Fin 5) ∈ X t},
          ((pathGraph 3).induce {t : Fin 3 | (0 : Fin 5) ∈ X t}).Reachable
            ⟨0, by simp [X]⟩ t := by
        rintro ⟨t, ht⟩
        fin_cases t
        · exact .refl _
        · exact Adj.reachable hadj01
        · have h1 : ((pathGraph 3).induce {t : Fin 3 | (0 : Fin 5) ∈ X t}).Adj
              ⟨0, by simp [X]⟩ ⟨1, by simp [X]⟩ := hadj01
          have h2 : ((pathGraph 3).induce {t : Fin 3 | (0 : Fin 5) ∈ X t}).Adj
              ⟨1, by simp [X]⟩ ⟨2, ht⟩ := hadj12
          exact h1.reachable.trans h2.reachable
      exact fun a b ↦ (to0 a).symm.trans (to0 b)
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;> simp [X] at ha hb ⊢
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;> simp [X] at ha hb
      · exact .refl _
      · exact Adj.reachable hadj01
      · exact Adj.reachable hadj01.symm
      · exact .refl _
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;> simp [X] at ha hb
      · exact .refl _
      · exact Adj.reachable hadj12
      · exact Adj.reachable hadj12.symm
      · exact .refl _
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;> simp [X] at ha hb ⊢
  · refine ⟨Set.toFinite _, ?_⟩
    fin_cases t <;> simp only [X] <;>
      exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans (by simp)) 1)

/-- Exact bramble number of the $5$-cycle: `brambleNumber (cycleGraph 5) = 3`. -/
theorem brambleNumber_cycleGraph_five : brambleNumber (cycleGraph 5) = 3 := by
  have hge := three_le_brambleNumber_cycleGraph_five
  have hweak := brambleNumber_le_treewidth_add_one (cycleGraph 5)
  have htw := treewidth_cycleGraph_five_le_two
  omega

/-- Exact treewidth of the $5$-cycle: `(cycleGraph 5).treewidth = 2`. -/
theorem treewidth_cycleGraph_five : (cycleGraph 5).treewidth = 2 := by
  have hge := three_le_brambleNumber_cycleGraph_five
  have hweak := brambleNumber_le_treewidth_add_one (cycleGraph 5)
  have htw := treewidth_cycleGraph_five_le_two
  omega

/-- The single-vertex $1 \times 1$ rectangular grid graph has bramble number `1`. -/
@[simp, grind =]
theorem brambleNumber_rectGridGraph_one :
    brambleNumber (Combinatorics.Grid.rectGridGraph 1 1) = 1 :=
  le_antisymm
    (by simpa using brambleNumber_le_natCard (Combinatorics.Grid.rectGridGraph 1 1))
    (one_le_brambleNumber (Combinatorics.Grid.rectGridGraph 1 1))

private def truncatedCrossBramble (r : ℕ) : Set (Set (Fin r × Fin r)) :=
  {B | ∃ i j : Fin (r - 1), B = rectGridCross i j} ∪ {rectGridBottomRow r, rectGridRightCol r}

private lemma isBramble_truncatedCrossBramble {r : ℕ} (hr : 2 ≤ r) :
    IsBramble (Combinatorics.Grid.rectGridGraph r r) (truncatedCrossBramble r) := by
  have hcb : ∀ i j : Fin (r - 1),
      Touches (Combinatorics.Grid.rectGridGraph r r) (rectGridCross i j) (rectGridBottomRow r) :=
    fun i j ↦ Or.inr ⟨(⟨r - 2, by omega⟩, ⟨j.val, by omega⟩),
      mem_rectGridCross.mpr (.inr ⟨rfl, by dsimp; omega⟩),
      (⟨r - 1, by omega⟩, ⟨j.val, by omega⟩), mem_rectGridBottomRow.mpr ⟨rfl, j.isLt⟩,
      Combinatorics.Grid.rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inl (by dsimp; omega)⟩)⟩
  have hcr : ∀ i j : Fin (r - 1),
      Touches (Combinatorics.Grid.rectGridGraph r r) (rectGridCross i j) (rectGridRightCol r) :=
    fun i j ↦ Or.inr ⟨(⟨i.val, by omega⟩, ⟨r - 2, by omega⟩),
      mem_rectGridCross.mpr (.inl ⟨rfl, by dsimp; omega⟩),
      (⟨i.val, by omega⟩, ⟨r - 1, by omega⟩), mem_rectGridRightCol.mpr rfl,
      Combinatorics.Grid.rectGridGraph_adj_iff.mpr (.inl ⟨rfl, .inl (by dsimp; omega)⟩)⟩
  have hbr :
      Touches (Combinatorics.Grid.rectGridGraph r r) (rectGridBottomRow r) (rectGridRightCol r) :=
    Or.inr ⟨(⟨r - 1, by omega⟩, ⟨r - 2, by omega⟩),
      mem_rectGridBottomRow.mpr ⟨rfl, by dsimp; omega⟩,
      (⟨r - 1, by omega⟩, ⟨r - 1, by omega⟩), mem_rectGridRightCol.mpr rfl,
      Combinatorics.Grid.rectGridGraph_adj_iff.mpr (.inl ⟨rfl, .inl (by dsimp; omega)⟩)⟩
  refine ⟨?_, ?_⟩
  · rintro B (⟨i, j, rfl⟩ | rfl | hB)
    · exact connected_induce_rectGridCross hr i j
    · exact connected_induce_rectGridBottomRow hr
    · rw [Set.mem_singleton_iff] at hB; subst hB; exact connected_induce_rectGridRightCol hr
  · rintro B₁ (⟨i₁, j₁, rfl⟩ | rfl | h₁) B₂ (⟨i₂, j₂, rfl⟩ | rfl | h₂)
    · exact Or.inl ⟨(⟨i₁.val, by omega⟩, ⟨j₂.val, by omega⟩),
        mem_rectGridCross.mpr (.inl ⟨rfl, j₂.isLt⟩), mem_rectGridCross.mpr (.inr ⟨rfl, i₁.isLt⟩)⟩
    · exact hcb i₁ j₁
    · rw [Set.mem_singleton_iff] at h₂; subst h₂; exact hcr i₁ j₁
    · exact (hcb i₂ j₂).symm
    · exact Or.inl ⟨(⟨r - 1, by omega⟩, ⟨0, by omega⟩),
        mem_rectGridBottomRow.mpr ⟨rfl, by dsimp; omega⟩,
        mem_rectGridBottomRow.mpr ⟨rfl, by dsimp; omega⟩⟩
    · rw [Set.mem_singleton_iff] at h₂; subst h₂; exact hbr
    · rw [Set.mem_singleton_iff] at h₁; subst h₁; exact (hcr i₂ j₂).symm
    · rw [Set.mem_singleton_iff] at h₁; subst h₁; exact hbr.symm
    · rw [Set.mem_singleton_iff] at h₁ h₂; subst h₁ h₂
      exact Or.inl ⟨(⟨0, by omega⟩, ⟨r - 1, by omega⟩),
        mem_rectGridRightCol.mpr rfl, mem_rectGridRightCol.mpr rfl⟩

private lemma le_brambleOrder_truncatedCrossBramble {r : ℕ} (hr : 2 ≤ r) :
    r + 1 ≤ brambleOrder (truncatedCrossBramble r) := by
  obtain ⟨H, hcov, hcard⟩ := (isBramble_truncatedCrossBramble hr).exists_isBrambleCover_ncard_eq
  rw [← hcard]
  exact le_ncard_of_hits_rectGridTruncatedCross hr
    (fun i j ↦ hcov (rectGridCross i j) (Or.inl ⟨i, j, rfl⟩))
    (hcov (rectGridBottomRow r) (Or.inr (Or.inl rfl)))
    (hcov (rectGridRightCol r) (Or.inr (Or.inr rfl)))

/-- Exact square-grid bramble number: for every `r ≥ 2`, the `r × r` rectangular grid graph has
bramble number `r + 1`, witnessed by the truncated-cross bramble. -/
theorem brambleNumber_rectGridGraph_self {r : ℕ} (hr : 2 ≤ r) :
    brambleNumber (Combinatorics.Grid.rectGridGraph r r) = r + 1 := by
  have hge : r + 1 ≤ brambleNumber (Combinatorics.Grid.rectGridGraph r r) :=
    (le_brambleOrder_truncatedCrossBramble hr).trans
      (isBramble_truncatedCrossBramble hr).brambleOrder_le_brambleNumber
  have hle : brambleNumber (Combinatorics.Grid.rectGridGraph r r) ≤ r + 1 := by
    have hweak := brambleNumber_le_treewidth_add_one (Combinatorics.Grid.rectGridGraph r r)
    have htw : (Combinatorics.Grid.rectGridGraph r r).treewidth ≤ r := by
      simpa using treewidth_rectGridGraph_le_min r r
    omega
  exact le_antisymm hle hge

/-- A bramble of hitting order `k + 1` in a finite simple graph `G` is an unconditional certificate
that `k ≤ G.treewidth`. -/
theorem le_treewidth_of_brambleOrder_eq [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) {k : ℕ} (hord : brambleOrder ℬ = k + 1) :
    k ≤ G.treewidth := by
  have hle := le_treewidth_of_isBramble hℬ
  omega

/-- For any fixed nonempty finite simple graph `G`, the Seymour–Thomas duality identity
`G.treewidth = brambleNumber G - 1` holds if and only if for every `k : ℕ`, `G.HasTreewidthLe k` is
equivalent to every bramble in `G` having order at most `k + 1`. -/
theorem treewidth_eq_brambleNumber_sub_one_iff_forall_hasTreewidthLe
    [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.treewidth = brambleNumber G - 1 ↔
      ∀ k : ℕ, G.HasTreewidthLe k ↔
        ∀ ℬ : Set (Set V), IsBramble G ℬ → brambleOrder ℬ ≤ k + 1 := by
  have hpos : 1 ≤ brambleNumber G := one_le_brambleNumber G
  have hweak : brambleNumber G - 1 ≤ G.treewidth := brambleNumber_sub_one_le_treewidth G
  constructor
  · intro heq k
    rw [← G.treewidth_le_iff_hasTreewidthLe]
    constructor
    · intro htw ℬ hℬ
      have hle : brambleOrder ℬ ≤ brambleNumber G := hℬ.brambleOrder_le_brambleNumber
      omega
    · intro hforall
      obtain ⟨ℬ, hℬ, hord⟩ := exists_isBramble_brambleOrder_eq_brambleNumber G
      have hle : brambleNumber G ≤ k + 1 := hord ▸ hforall ℬ hℬ
      omega
  · intro hiff
    have htw : G.HasTreewidthLe (brambleNumber G - 1) := by
      rw [hiff]
      intro ℬ hℬ
      have hle : brambleOrder ℬ ≤ brambleNumber G := hℬ.brambleOrder_le_brambleNumber
      omega
    exact le_antisymm (G.treewidth_le_iff_hasTreewidthLe.mpr htw) hweak

/-- Verification of `tw(G) = bn(G) - 1` on every nonempty finite edgeless graph. -/
theorem treewidth_eq_brambleNumber_sub_one_bot [Finite V] [Nonempty V] :
    (⊥ : SimpleGraph V).treewidth = brambleNumber (⊥ : SimpleGraph V) - 1 := by
  have htw : (⊥ : SimpleGraph V).treewidth = 0 := treewidth_eq_zero_iff.mpr rfl
  rw [htw, brambleNumber_bot]

/-- Verification of `tw(G) = bn(G) - 1` on every finite complete graph. -/
theorem treewidth_eq_brambleNumber_sub_one_top [Finite V] :
    (⊤ : SimpleGraph V).treewidth = brambleNumber (⊤ : SimpleGraph V) - 1 := by
  rw [treewidth_top_eq_natCard_sub_one, brambleNumber_top]

/-- Verification of `tw(G) = bn(G) - 1` on the $5$-cycle `cycleGraph 5`. -/
theorem treewidth_eq_brambleNumber_sub_one_cycleGraph_five :
    (cycleGraph 5).treewidth = brambleNumber (cycleGraph 5) - 1 := by
  rw [treewidth_cycleGraph_five, brambleNumber_cycleGraph_five]

/-- Verification of `tw(G) = bn(G) - 1` on every nonempty square grid `r × r` (`r ≥ 1`). -/
theorem treewidth_eq_brambleNumber_sub_one_rectGridGraph_self {r : ℕ} (hr : 1 ≤ r) :
    (Combinatorics.Grid.rectGridGraph r r).treewidth =
      brambleNumber (Combinatorics.Grid.rectGridGraph r r) - 1 := by
  by_cases hr2 : 2 ≤ r
  · rw [treewidth_rectGridGraph_self hr2, brambleNumber_rectGridGraph_self hr2]; omega
  · have hr1 : r = 1 := by omega
    subst hr1
    rw [treewidth_rectGridGraph_one, brambleNumber_rectGridGraph_one]

end ExactBrambleNumbers

/-! ### Weighted balanced separators -/

section WeightedBalancedSeparators

variable {V I : Type*}

/-- Additive vertex-weight sum $\mu(A) = \sum_{v \in A} \mu(v)$ of a subset `A : Set V` on a
finite vertex type `V`. -/
@[expose] noncomputable def vertexWeightSum [Finite V] (μ : V → ℝ) (A : Set V) : ℝ :=
  (Set.toFinite A).toFinset.sum μ

/-- Definitional expansion of `PaperLib.SimpleGraph.Bramble.vertexWeightSum`. -/
lemma vertexWeightSum_def [Finite V] (μ : V → ℝ) (A : Set V) :
    vertexWeightSum μ A = (Set.toFinite A).toFinset.sum μ := rfl

/-- The vertex-weight sum of the empty set is `0`. -/
@[simp, grind =]
lemma vertexWeightSum_empty [Finite V] (μ : V → ℝ) :
    vertexWeightSum μ ∅ = 0 := by
  simp [vertexWeightSum_def]

/-- The vertex-weight sum of `Set.univ` equals `∑ v : V, μ v`. -/
@[simp, grind =]
lemma vertexWeightSum_univ [Fintype V] (μ : V → ℝ) :
    vertexWeightSum μ Set.univ = ∑ v : V, μ v := by
  simp [vertexWeightSum_def]

/-- The vertex-weight sum of a singleton `{v}` equals `μ v`. -/
@[simp, grind =]
lemma vertexWeightSum_singleton [Finite V] (μ : V → ℝ) (v : V) :
    vertexWeightSum μ {v} = μ v := by
  simp [vertexWeightSum_def]

/-- For nonnegative vertex weights, `vertexWeightSum μ A` is nonnegative. -/
theorem vertexWeightSum_nonneg [Finite V] {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) (A : Set V) :
    0 ≤ vertexWeightSum μ A :=
  Finset.sum_nonneg fun v _ ↦ hμ v

/-- For nonnegative vertex weights, the weights of two disjoint subsets sum to at most the total
weight of `Set.univ`. -/
theorem vertexWeightSum_add_le_univ_of_disjoint [Finite V] {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v)
    {A₁ A₂ : Set V} (hdisj : Disjoint A₁ A₂) :
    vertexWeightSum μ A₁ + vertexWeightSum μ A₂ ≤ vertexWeightSum μ Set.univ := by
  classical
  have hdf : Disjoint (Set.toFinite A₁).toFinset (Set.toFinite A₂).toFinset :=
    Set.Finite.disjoint_toFinset.mpr hdisj
  simpa only [vertexWeightSum_def, ← Finset.sum_union hdf] using
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun v _ ↦ (Set.toFinite Set.univ).mem_toFinset.mpr (Set.mem_univ v))
      (fun v _ _ ↦ hμ v)

/-- A vertex subset `S : Set V` is a *$\frac{1}{2}$-weighted balanced separator* of size at most
`b` with respect to `μ : V → ℝ` (`PaperLib.SimpleGraph.Bramble.IsWeightedBalancedSeparator G μ b S`)
if
`S.ncard ≤ b` and every connected component `C` of `G - S = G.induce Sᶜ` satisfies
`vertexWeightSum μ (Subtype.val '' C.supp) ≤ (1 / 2 : ℝ) * vertexWeightSum μ Set.univ`. -/
@[expose] def IsWeightedBalancedSeparator [Finite V] (G : SimpleGraph V) (μ : V → ℝ)
    (b : ℕ) (S : Set V) : Prop :=
  S.ncard ≤ b ∧
    ∀ C : (G.induce Sᶜ).ConnectedComponent,
      vertexWeightSum μ (Subtype.val '' C.supp) ≤ (1 / 2 : ℝ) * vertexWeightSum μ Set.univ

/-- Definitional expansion of `PaperLib.SimpleGraph.Bramble.IsWeightedBalancedSeparator`. -/
lemma isWeightedBalancedSeparator_def [Finite V] (G : SimpleGraph V) (μ : V → ℝ)
    (b : ℕ) (S : Set V) :
    IsWeightedBalancedSeparator G μ b S =
      (S.ncard ≤ b ∧
        ∀ C : (G.induce Sᶜ).ConnectedComponent,
          vertexWeightSum μ (Subtype.val '' C.supp) ≤
            (1 / 2 : ℝ) * vertexWeightSum μ Set.univ) := rfl

/-- Characterization of `PaperLib.SimpleGraph.Bramble.IsWeightedBalancedSeparator` by the
cardinality bound
`S.ncard ≤ b` and the $\frac{1}{2}$-weight bound on every component of `G - S`. -/
@[grind =]
lemma isWeightedBalancedSeparator_iff [Finite V] {G : SimpleGraph V} {μ : V → ℝ}
    {b : ℕ} {S : Set V} :
    IsWeightedBalancedSeparator G μ b S ↔
      S.ncard ≤ b ∧
        ∀ C : (G.induce Sᶜ).ConnectedComponent,
          vertexWeightSum μ (Subtype.val '' C.supp) ≤
            (1 / 2 : ℝ) * vertexWeightSum μ Set.univ := Iff.rfl

/-- Relaxing the cardinality bound preserves
`PaperLib.SimpleGraph.Bramble.IsWeightedBalancedSeparator`. -/
theorem IsWeightedBalancedSeparator.mono_bound [Finite V] {G : SimpleGraph V} {μ : V → ℝ}
    {b b' : ℕ} {S : Set V} (h : IsWeightedBalancedSeparator G μ b S) (hb : b ≤ b') :
    IsWeightedBalancedSeparator G μ b' S :=
  ⟨h.1.trans hb, h.2⟩

private lemma connected_induce_image_connectedComponent_supp (G : SimpleGraph V) (U : Set V)
    (C : (G.induce U).ConnectedComponent) :
    (G.induce (Subtype.val '' C.supp)).Connected := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  have : Nonempty (Subtype.val '' C.supp) := ⟨⟨x₀.1, x₀, hx₀, rfl⟩⟩
  refine ⟨fun ⟨_, x, hx, hu⟩ ⟨_, y, hy, hv⟩ ↦ ?_⟩
  subst hu hv
  have hreach : (G.induce U).Reachable x y :=
    ConnectedComponent.exact (((C.mem_supp_iff x).mp hx).trans ((C.mem_supp_iff y).mp hy).symm)
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : U} (_ : (G.induce U).Walk a b) (ha : a ∈ C.supp),
      ∃ hb : b ∈ C.supp,
        (G.induce (Subtype.val '' C.supp)).Reachable ⟨a.1, a, ha, rfl⟩ ⟨b.1, b, hb, rfl⟩ := by
    intro a b q ha
    induction q with
    | nil => exact ⟨ha, Reachable.refl _⟩
    | @cons a a' _ hadj _ ih =>
      have ha' : a' ∈ C.supp := by
        rw [C.mem_supp_iff] at ha ⊢
        exact (ConnectedComponent.eq.mpr ⟨hadj.toWalk⟩).symm.trans ha
      obtain ⟨hb, hrb⟩ := ih ha'
      have hadj' : (G.induce (Subtype.val '' C.supp)).Adj
          ⟨a.1, a, ha, rfl⟩ ⟨a'.1, a', ha', rfl⟩ := hadj
      exact ⟨hb, hadj'.reachable.trans hrb⟩
  exact (hwalk p hx).2

/-- **Robertson–Seymour Tree-Decomposition Balanced Separator Lemma**: for any tree decomposition
`(T, X)` of a finite simple graph `G` and any nonnegative vertex weights `μ : V → ℝ`, some bag
`X t` separates `G` so that every connected component of `G - X t` has weight at most
`(1 / 2) * vertexWeightSum μ Set.univ`. -/
theorem IsTreeDecomposition.exists_bag_weighted_balanced [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) :
    ∃ t : I, ∀ C : (G.induce (X t)ᶜ).ConnectedComponent,
      vertexWeightSum μ (Subtype.val '' C.supp) ≤ (1 / 2 : ℝ) * vertexWeightSum μ Set.univ := by
  let ℬ : Set (Set V) :=
    {A : Set V | (G.induce A).Connected ∧
      (1 / 2 : ℝ) * vertexWeightSum μ Set.univ < vertexWeightSum μ A}
  have hℬ : IsBramble G ℬ := by
    refine ⟨fun _ hA ↦ hA.1, fun A₁ h₁ A₂ h₂ ↦ ?_⟩
    apply Touches.of_nonempty_inter
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint A₁ A₂ := Set.disjoint_iff_inter_eq_empty.mpr hempty
    have hsum := vertexWeightSum_add_le_univ_of_disjoint hμ hdisj
    linarith [h₁.2, h₂.2]
  obtain ⟨t, ht⟩ := IsTreeDecomposition.exists_bag_isBrambleCover hTD hℬ (Set.toFinite ℬ)
  refine ⟨t, fun C ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hmem : Subtype.val '' C.supp ∈ ℬ :=
    ⟨connected_induce_image_connectedComponent_supp G (X t)ᶜ C, hgt⟩
  obtain ⟨_, hvbag, x, -, rfl⟩ := ht (Subtype.val '' C.supp) hmem
  exact x.2 hvbag

/-- **Robertson–Seymour Treewidth-to-Balanced-Separator Theorem**: every finite simple graph `G`
admits, for every nonnegative `μ : V → ℝ`, a $\frac{1}{2}$-weighted balanced separator of
cardinality at most `G.treewidth + 1`. -/
theorem exists_isWeightedBalancedSeparator_le_treewidth_add_one [Finite V]
    (G : SimpleGraph V) {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) :
    ∃ S : Set V, IsWeightedBalancedSeparator G μ (G.treewidth + 1) S := by
  obtain ⟨_, _, X, hTD, hbags⟩ := G.hasTreewidthLe_treewidth
  obtain ⟨t, ht⟩ := IsTreeDecomposition.exists_bag_weighted_balanced hTD hμ
  exact ⟨X t, (hbags t).2, ht⟩

/-- Non-vacuity example for `PaperLib.SimpleGraph.Bramble.IsWeightedBalancedSeparator` on a
nontrivial
finite graph (`pathGraph 3` on `Fin 3`). -/
theorem exists_nontrivial_isWeightedBalancedSeparator :
    ∃ (V : Type) (_ : Finite V) (_ : Nontrivial V) (G : SimpleGraph V) (S : Set V),
      IsWeightedBalancedSeparator G (fun _ ↦ 1) 2 S := by
  obtain ⟨S, hS⟩ := exists_isWeightedBalancedSeparator_le_treewidth_add_one (pathGraph 3)
    (μ := fun _ ↦ 1) (fun _ ↦ zero_le_one)
  rw [treewidth_pathGraph_three] at hS
  exact ⟨Fin 3, inferInstance, inferInstance, pathGraph 3, S, hS⟩

/-- Non-tautology example for `PaperLib.SimpleGraph.Bramble.IsWeightedBalancedSeparator` on a
nontrivial
finite graph: the empty set is not a $\frac{1}{2}$-balanced separator of `pathGraph 3` under unit
weights. -/
theorem not_isWeightedBalancedSeparator_pathGraph_three_empty :
    ¬ IsWeightedBalancedSeparator (pathGraph 3) (fun _ ↦ 1) 1 ∅ := by
  rintro ⟨-, hbal⟩
  let x₀ : ↑((∅ : Set (Fin 3))ᶜ) := ⟨0, Set.notMem_empty 0⟩
  let C := ((pathGraph 3).induce (∅ : Set (Fin 3))ᶜ).connectedComponentMk x₀
  have h01 : ((pathGraph 3).induce (∅ : Set (Fin 3))ᶜ).Adj
      ⟨0, Set.notMem_empty 0⟩ ⟨1, Set.notMem_empty 1⟩ := by simp [pathGraph_adj]
  have h12 : ((pathGraph 3).induce (∅ : Set (Fin 3))ᶜ).Adj
      ⟨1, Set.notMem_empty 1⟩ ⟨2, Set.notMem_empty 2⟩ := by simp [pathGraph_adj]
  have hsupp : Subtype.val '' C.supp = Set.univ := by
    ext v
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    refine ⟨⟨v, Set.notMem_empty v⟩, ?_, rfl⟩
    rw [ConnectedComponent.mem_supp_iff]
    apply ConnectedComponent.eq.mpr
    fin_cases v
    · exact .refl _
    · exact h01.symm.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
  have hle := hbal C
  rw [hsupp, vertexWeightSum_univ] at hle
  norm_num at hle

end WeightedBalancedSeparators

end PaperLib.SimpleGraph.Bramble
