module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Vertex Separators, Cuts of Small Chromatic Number, and Chen–Yu's Stable Cut Theorem

This module develops vertex separators, cuts of bounded chromatic number, extremal join and cycle
sharpness witnesses, and Chen–Yu's exact edge-density threshold for stable cuts in finite simple
graphs:

1. **Vertex separators (`PaperLib.SimpleGraph.IsSeparator`)**:
   A vertex subset `X : Set V` is a separator of `G : SimpleGraph V` if deleting `X` leaves a
   non-preconnected induced subgraph `G.induce Xᶜ`. We establish reachability characterizations,
   graph isomorphism invariance, spanning-subgraph antimonotonicity, empty/universal behavior,
   and neighborhood separators around non-universal vertices.
2. **Cuts of small chromatic number (`SimpleGraph.HasSmallChromaticCut`)**:
   A graph `G` admits a cut of chromatic number strictly less than `k` if there exists a separator
   `X` with `(G.induce X).chromaticNumber < k`. We characterize `k = 0` (impossible), `k = 1`
   (non-preconnectedness, hence guaranteed when `G.edgeFinset.card < Fintype.card V - 1`), `k = 2`
   (existence of an independent/stable separator), and `k + 1` (`k`-colorable separator), together
   with the degree-sum bound giving a cut of chromatic number less than `k` whenever
   `k + 1 ≤ Fintype.card V` and `2 * G.edgeFinset.card < k * Fintype.card V`.
3. **The Bipartite Cut Conjecture (`SimpleGraph.BipartiteCutConjecture`)**:
   Canonical `Prop` formulation of the conjecture of Bogdanov, Neustroeva, Sokolov, Volostnov,
   Russkin, and Voronov (2025) that every finite `n`-vertex simple graph with fewer than `3n - 6`
   edges admits a bipartite cut (`HasSmallChromaticCut 3`), along with universe-polymorphic
   equivalence across arbitrary `Fintype` vertex types.
4. **Sharpness and base-case witnesses (`SimpleGraph.cliqueJoinIndep`, `SimpleGraph.cycleGraph`)**:
   The join `cliqueJoinIndep k m := (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin m))` has
   `k * m + k.choose 2` edges (average degree strictly less than `2k`), yet every separator
   contains the entire `k`-clique `Set.range Sum.inl` and therefore has chromatic number at least
   `k`. Likewise, `cycleGraph n` (`3 ≤ n`) has `n` edges and admits no cut of chromatic number less
   than `1`.
5. **Chen–Yu's Stable Cut Theorem (2002)**:
   Every finite simple graph `G` on `n` vertices with `G.edgeFinset.card < 2 * n - 3` admits an
   independent separator (`HasSmallChromaticCut 2`), proved under standard Lean axioms by rooted
   strong induction on `n` via `K₂`-cutset decomposition and triangle-edge contraction; the
   extremal graph `cliqueJoinIndep 2 (n - 2)` (`2 ≤ n`) has `2 * n - 3` edges and no stable cut.

## Main declarations

- `PaperLib.SimpleGraph.IsSeparator`, `SimpleGraph.isSeparator_def`, `SimpleGraph.isSeparator_iff`,
  `SimpleGraph.isSeparator_iff_exists_not_reachable`, `SimpleGraph.Iso.isSeparator_iff`,
  `SimpleGraph.isSeparator_mono_graph`, `SimpleGraph.not_isSeparator_univ`,
  `SimpleGraph.isSeparator_empty_iff`, `SimpleGraph.isSeparator_neighborSet`
- `SimpleGraph.HasSmallChromaticCut`, `SimpleGraph.hasSmallChromaticCut_def`,
  `SimpleGraph.hasSmallChromaticCut_iff`, `SimpleGraph.HasSmallChromaticCut.mono`,
  `SimpleGraph.HasSmallChromaticCut.mono_graph`, `SimpleGraph.Iso.hasSmallChromaticCut_iff`,
  `SimpleGraph.not_hasSmallChromaticCut_zero`, `SimpleGraph.hasSmallChromaticCut_one_iff`,
  `SimpleGraph.hasSmallChromaticCut_two_iff`, `SimpleGraph.hasSmallChromaticCut_succ_iff`,
  `SimpleGraph.hasSmallChromaticCut_one_of_card_edgeFinset_lt`,
  `SimpleGraph.hasSmallChromaticCut_of_two_mul_card_edgeFinset_lt`
- `SimpleGraph.BipartiteCutConjecture`, `SimpleGraph.bipartiteCutConjecture_def`,
  `SimpleGraph.bipartiteCutConjecture_iff`, `SimpleGraph.BipartiteCutConjectureUniv`
- `SimpleGraph.cliqueJoinIndep`, `SimpleGraph.card_edgeFinset_cliqueJoinIndep`,
  `SimpleGraph.two_mul_card_edgeFinset_cliqueJoinIndep`,
  `SimpleGraph.mem_of_isSeparator_cliqueJoinIndep`,
  `SimpleGraph.le_chromaticNumber_induce_of_isSeparator_cliqueJoinIndep`,
  `SimpleGraph.not_hasSmallChromaticCut_cliqueJoinIndep`,
  `SimpleGraph.card_edgeFinset_cycleGraph_of_three_le`,
  `SimpleGraph.not_hasSmallChromaticCut_one_cycleGraph`
- `SimpleGraph.exists_isIndepSet_separator_of_card_edgeFinset_lt`,
  `SimpleGraph.hasSmallChromaticCut_two_of_card_edgeFinset_lt`,
  `SimpleGraph.card_edgeFinset_cliqueJoinIndep_two`,
  `SimpleGraph.not_hasSmallChromaticCut_two_cliqueJoinIndep`
-/

public section

namespace PaperLib.SimpleGraph

/-- A vertex subset `X ⊆ V` is a **separator** of `G` if the induced subgraph `G[V \ X]` is not
preconnected (i.e. `V \ X` contains two vertices with no walk between them in `G[V \ X]`). -/
def IsSeparator {V : Type*} (G : _root_.SimpleGraph V) (X : Set V) : Prop :=
  ¬ (G.induce Xᶜ).Preconnected

end PaperLib.SimpleGraph

namespace SimpleGraph

open PaperLib.SimpleGraph (IsSeparator)

/-! ### 1. Vertex Separators -/

section Separator

variable {V W : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsSeparator`. -/
theorem isSeparator_def (G : SimpleGraph V) (X : Set V) :
    IsSeparator G X = ¬ (G.induce Xᶜ).Preconnected := by
  rfl

@[simp, grind =]
theorem isSeparator_iff {X : Set V} :
    IsSeparator G X ↔ ¬ (G.induce Xᶜ).Preconnected := by
  rfl

/-- Explicit reachability characterization of `PaperLib.SimpleGraph.IsSeparator`: `X` separates `G`
if and only if there exist two vertices outside `X` not reachable from one another in
`G.induce Xᶜ`. -/
theorem isSeparator_iff_exists_not_reachable {X : Set V} :
    IsSeparator G X ↔ ∃ u v : (Xᶜ : Set V), ¬ (G.induce Xᶜ).Reachable u v := by
  simp [IsSeparator, Preconnected]

private def isoInduceSet (e : G ≃g G') (X : Set V) :
    G.induce X ≃g G'.induce (e '' X) where
  toFun x := ⟨e x.1, x.1, x.2, rfl⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

private def isoInduceCompl (e : G ≃g G') (X : Set V) :
    G.induce Xᶜ ≃g G'.induce (e '' X)ᶜ where
  toFun x := ⟨e x.1, fun ⟨_, hu, hux⟩ ↦ x.2 (e.injective hux ▸ hu)⟩
  invFun y := ⟨e.symm y.1, fun h ↦ y.2 ⟨e.symm y.1, h, e.apply_symm_apply y.1⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

/-- Graph isomorphisms preserve and reflect vertex separators. -/
theorem Iso.isSeparator_iff (e : G ≃g G') {X : Set V} :
    IsSeparator G' (e '' X) ↔ IsSeparator G X := by
  rw [SimpleGraph.isSeparator_iff, SimpleGraph.isSeparator_iff,
    (isoInduceCompl e X).preconnected_iff]

/-- Deleting edges preserves separators: if `H ≤ G` and `X` separates `G`, then `X` separates
`H`. -/
theorem isSeparator_mono_graph (hHG : H ≤ G) {X : Set V} (hX : IsSeparator G X) :
    IsSeparator H X := by
  rw [isSeparator_iff] at hX ⊢
  exact fun hp ↦ hX (hp.mono fun u v huv ↦ hHG huv)

/-- The entire vertex set `Set.univ` is never a separator, because `∅` is vacuously
preconnected. -/
theorem not_isSeparator_univ (G : SimpleGraph V) : ¬ IsSeparator G Set.univ := by
  rw [isSeparator_iff, Set.compl_univ]
  exact not_not.mpr Preconnected.of_subsingleton

/-- The empty set `∅` separates `G` if and only if `G` itself is not preconnected. -/
theorem isSeparator_empty_iff : IsSeparator G ∅ ↔ ¬ G.Preconnected := by
  let φ : G.induce (∅ : Set V)ᶜ ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [isSeparator_iff, φ.preconnected_iff]

/-- If `X` contains every neighbor of `v`, `v ∉ X`, and some other vertex `w ≠ v` also lies
outside `X`, then `X` separates `v` from `w` and hence is a separator of `G`. -/
theorem isSeparator_neighborSet {X : Set V} {v : V}
    (hsub : G.neighborSet v ⊆ X) (hv : v ∉ X) (hw : ∃ w ∉ X, w ≠ v) :
    IsSeparator G X := by
  obtain ⟨w, hwX, hwv⟩ := hw
  rw [isSeparator_iff_exists_not_reachable]
  refine ⟨⟨v, hv⟩, ⟨w, hwX⟩, ?_⟩
  rintro ⟨p⟩
  cases p with
  | nil => exact hwv.symm rfl
  | @cons _ u _ hadj _ => exact u.2 (hsub hadj)

end Separator

/-! ### 2. Cuts of Small Chromatic Number -/

section SmallChromaticCut

variable {V W : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- A simple graph `G` admits a **cut of chromatic number less than `k`** if there exists a vertex
separator `X ⊆ V` whose induced subgraph `G[X]` has chromatic number strictly less than `k`. -/
def HasSmallChromaticCut (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ X : Set V, IsSeparator G X ∧ (G.induce X).chromaticNumber < k

/-- Definitional unfolding of `SimpleGraph.HasSmallChromaticCut`. -/
theorem hasSmallChromaticCut_def (G : SimpleGraph V) (k : ℕ) :
    G.HasSmallChromaticCut k =
      ∃ X : Set V, IsSeparator G X ∧ (G.induce X).chromaticNumber < k := by
  rfl

@[simp, grind =]
theorem hasSmallChromaticCut_iff {k : ℕ} :
    G.HasSmallChromaticCut k ↔
      ∃ X : Set V, IsSeparator G X ∧ (G.induce X).chromaticNumber < k := by
  rfl

/-- Upward monotonicity of `SimpleGraph.HasSmallChromaticCut` in the chromatic threshold `k`. -/
theorem HasSmallChromaticCut.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : G.HasSmallChromaticCut k₁) :
    G.HasSmallChromaticCut k₂ := by
  obtain ⟨X, hsep, hchi⟩ := h
  exact ⟨X, hsep, hchi.trans_le (Nat.cast_le.mpr hk)⟩

/-- Spanning-subgraph antimonotonicity of `SimpleGraph.HasSmallChromaticCut`: if `H ≤ G` and `G`
admits a separator of chromatic number `< k`, then so does `H`. -/
theorem HasSmallChromaticCut.mono_graph (hHG : H ≤ G) {k : ℕ} (h : G.HasSmallChromaticCut k) :
    H.HasSmallChromaticCut k := by
  obtain ⟨X, hsep, hchi⟩ := h
  refine ⟨X, isSeparator_mono_graph hHG hsep, ?_⟩
  exact (chromaticNumber_mono (G.induce X) fun u v huv ↦ hHG huv).trans_lt hchi

/-- Graph isomorphisms preserve `SimpleGraph.HasSmallChromaticCut`. -/
theorem Iso.hasSmallChromaticCut_iff (e : G ≃g G') {k : ℕ} :
    G.HasSmallChromaticCut k ↔ G'.HasSmallChromaticCut k := by
  refine ⟨fun ⟨X, hsep, hchi⟩ ↦ ?_, fun ⟨Y, hsep, hchi⟩ ↦ ?_⟩
  · refine ⟨e '' X, (e.isSeparator_iff).mpr hsep, ?_⟩
    rwa [← chromaticNumber_congr (isoInduceSet e X)]
  · refine ⟨e.symm '' Y, (e.symm.isSeparator_iff).mpr hsep, ?_⟩
    rwa [← chromaticNumber_congr (isoInduceSet e.symm Y)]

/-- No graph admits a cut of chromatic number strictly less than `0`. -/
theorem not_hasSmallChromaticCut_zero (G : SimpleGraph V) : ¬ G.HasSmallChromaticCut 0 := by
  rintro ⟨_, _, hchi⟩
  exact not_lt_zero hchi

/-- Characterization at `k + 1`: a graph admits a cut of chromatic number strictly less than
`k + 1` if and only if it admits a `k`-colorable separator. -/
theorem hasSmallChromaticCut_succ_iff {k : ℕ} :
    G.HasSmallChromaticCut (k + 1) ↔ ∃ X : Set V, IsSeparator G X ∧ (G.induce X).Colorable k := by
  simp_rw [hasSmallChromaticCut_iff, Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff
    (ENat.natCast_ne_top k), chromaticNumber_le_iff_colorable]

/-- Characterization at `k = 1`: `G` admits a cut of chromatic number `< 1` if and only if `G` is
not preconnected (since only the empty separator is `0`-colorable). -/
theorem hasSmallChromaticCut_one_iff :
    G.HasSmallChromaticCut 1 ↔ ¬ G.Preconnected := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, hasSmallChromaticCut_succ_iff]
  refine ⟨fun ⟨X, hsep, hcol⟩ ↦ ?_, fun hnp ↦ ⟨∅, isSeparator_empty_iff.mpr hnp, by simp⟩⟩
  rw [colorable_zero_iff, Set.isEmpty_coe_sort] at hcol
  subst hcol
  exact isSeparator_empty_iff.mp hsep

private lemma induce_eq_bot_iff_isIndepSet {X : Set V} :
    G.induce X = ⊥ ↔ G.IsIndepSet X := by
  refine ⟨fun h u hu v hv _ hadj ↦ ?_, fun h ↦ eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ ?_⟩
  · have hadj' : (G.induce X).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    rw [h] at hadj'
    exact hadj'
  · exact h u.2 v.2 (Subtype.coe_ne_coe.mpr hadj.ne) hadj

/-- Characterization at `k = 2`: `G` admits a cut of chromatic number `< 2` if and only if `G`
admits a **stable cut** (a separator that is an independent set). -/
theorem hasSmallChromaticCut_two_iff :
    G.HasSmallChromaticCut 2 ↔ ∃ X : Set V, IsSeparator G X ∧ G.IsIndepSet X := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, hasSmallChromaticCut_succ_iff]
  simp_rw [colorable_one_iff, induce_eq_bot_iff_isIndepSet]

/-- Every finite graph `G` on `n ≥ 2` vertices with fewer than `n - 1` edges is not preconnected. -/
theorem not_preconnected_of_card_edgeFinset_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (hedges : G.edgeFinset.card < Fintype.card V - 1) :
    ¬ G.Preconnected := by
  intro hp
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hc : G.Connected := ⟨hp⟩
  have hle := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at hle
  omega

/-- Base-case density bound (`k = 1`): every finite graph on `n ≥ 2` vertices with fewer than
`n - 1` edges admits a cut of chromatic number less than `1`. -/
theorem hasSmallChromaticCut_one_of_card_edgeFinset_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (hedges : G.edgeFinset.card < Fintype.card V - 1) :
    G.HasSmallChromaticCut 1 :=
  hasSmallChromaticCut_one_iff.mpr (not_preconnected_of_card_edgeFinset_lt hV hedges)

/-- General minimum-degree bound: every finite graph `G` on at least `k + 1` vertices with average
degree strictly less than `k` (i.e. `2 * |E(G)| < k * |V(G)|`) admits a separator of chromatic
number strictly less than `k` (namely the open neighborhood of a minimum-degree vertex). -/
theorem hasSmallChromaticCut_of_two_mul_card_edgeFinset_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hV : k + 1 ≤ Fintype.card V)
    (hedges : 2 * G.edgeFinset.card < k * Fintype.card V) :
    G.HasSmallChromaticCut k := by
  classical
  have hex : ∃ v : V, G.degree v < k := by
    by_contra! hge
    have hsum : k * Fintype.card V ≤ ∑ v : V, G.degree v := by
      simpa [Finset.sum_const, Finset.card_univ, mul_comm] using
        Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hge v
    rw [G.sum_degrees_eq_twice_card_edges] at hsum
    omega
  obtain ⟨v, hv⟩ := hex
  have hex_w : ∃ w ∉ G.neighborSet v, w ≠ v := by
    have hcard : (insert v (G.neighborFinset v)).card ≤ k := by
      calc (insert v (G.neighborFinset v)).card
          ≤ 1 + (G.neighborFinset v).card := by
            rw [Nat.add_comm]
            exact Finset.card_insert_le v (G.neighborFinset v)
        _ = 1 + G.degree v := by rw [G.card_neighborFinset_eq_degree]
        _ ≤ k := by omega
    have hlt : (insert v (G.neighborFinset v)).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]
      omega
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, mem_neighborFinset, not_or] at hw
    exact ⟨w, hw.2, hw.1⟩
  refine ⟨G.neighborSet v,
    isSeparator_neighborSet Set.Subset.rfl (G.notMem_neighborSet_self) hex_w, ?_⟩
  calc (G.induce (G.neighborSet v)).chromaticNumber
      ≤ Fintype.card (G.neighborSet v) := chromaticNumber_le_card
    _ = G.degree v := by rw [G.card_neighborSet_eq_degree]
    _ < k := by exact_mod_cast hv

end SmallChromaticCut

/-! ### 3. The Bipartite Cut Conjecture -/

section Conjecture

universe u

private lemma card_edgeFinset_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.edgeFinset.card = H.edgeFinset.card := by
  have h2 : 2 * G.edgeFinset.card = 2 * H.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← H.sum_degrees_eq_twice_card_edges]
    calc ∑ v : V, G.degree v
        = ∑ v : V, H.degree (e v) := Finset.sum_congr rfl fun v _ ↦ (e.degree_eq v).symm
      _ = ∑ w : W, H.degree w := e.toEquiv.sum_comp (fun w ↦ H.degree w)
  omega

/-- Universe-polymorphic **Bipartite Cut Conjecture** (Bogdanov, Neustroeva, Sokolov, Volostnov,
Russkin, and Voronov, 2025): every finite simple graph `G` on `V : Type u` with fewer than
`3 * |V| - 6` edges admits a bipartite cut (`HasSmallChromaticCut 3`). -/
def BipartiteCutConjectureUniv : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.edgeFinset.card < 3 * Fintype.card V - 6 → G.HasSmallChromaticCut 3

/-- Definitional unfolding of `SimpleGraph.BipartiteCutConjectureUniv`. -/
theorem bipartiteCutConjectureUniv_def :
    BipartiteCutConjectureUniv.{u} =
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.edgeFinset.card < 3 * Fintype.card V - 6 → G.HasSmallChromaticCut 3 := by
  rfl

@[simp, grind =]
theorem bipartiteCutConjectureUniv_iff :
    BipartiteCutConjectureUniv.{u} ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.edgeFinset.card < 3 * Fintype.card V - 6 → G.HasSmallChromaticCut 3 := by
  rfl

/-- The **Bipartite Cut Conjecture** (Bogdanov, Neustroeva, Sokolov, Volostnov, Russkin, and
Voronov, 2025): every finite simple graph `G` on `n` vertices with `|E(G)| < 3n - 6` admits a
bipartite separator (`G.HasSmallChromaticCut 3`). -/
def BipartiteCutConjecture : Prop :=
  BipartiteCutConjectureUniv.{0}

/-- Definitional unfolding of `SimpleGraph.BipartiteCutConjecture`. -/
theorem bipartiteCutConjecture_def :
    BipartiteCutConjecture =
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.edgeFinset.card < 3 * Fintype.card V - 6 → G.HasSmallChromaticCut 3 := by
  rfl

@[simp, grind =]
theorem bipartiteCutConjecture_iff :
    BipartiteCutConjecture ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.edgeFinset.card < 3 * Fintype.card V - 6 → G.HasSmallChromaticCut 3 := by
  rfl

/-- Equivalence between `SimpleGraph.BipartiteCutConjecture` and its universe-polymorphic
formulation `SimpleGraph.BipartiteCutConjectureUniv.{u}` across all universes `u`. -/
theorem bipartiteCutConjecture_iff_univ :
    BipartiteCutConjecture ↔ BipartiteCutConjectureUniv.{u} := by
  rw [bipartiteCutConjecture_iff, bipartiteCutConjectureUniv_iff]
  refine ⟨fun h V _ G _ hedges ↦ ?_, fun h V _ G _ hedges ↦ ?_⟩
  · classical
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let φ : G' ≃g G := ⟨e.symm, Iff.rfl⟩
    have hedges' : G'.edgeFinset.card < 3 * Fintype.card (Fin (Fintype.card V)) - 6 := by
      rwa [card_edgeFinset_congr φ, Fintype.card_fin]
    exact φ.hasSmallChromaticCut_iff.mp (h (Fin (Fintype.card V)) G' hedges')
  · classical
    let e : ULift.{u} V ≃ V := Equiv.ulift
    let G' : SimpleGraph (ULift.{u} V) := G.comap e
    let φ : G' ≃g G := ⟨e, Iff.rfl⟩
    have hedges' : G'.edgeFinset.card < 3 * Fintype.card (ULift.{u} V) - 6 := by
      rwa [card_edgeFinset_congr φ, Fintype.card_ulift]
    exact φ.hasSmallChromaticCut_iff.mp (h (ULift.{u} V) G' hedges')

end Conjecture

/-! ### 4. Sharpness and Base-Case Witnesses -/

section Witnesses

/-- The complete join `(⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin m))` of a `k`-clique
and an `m`-vertex independent set on `Fin k ⊕ Fin m`. -/
def cliqueJoinIndep (k m : ℕ) : SimpleGraph (Fin k ⊕ Fin m) :=
  (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin m))

/-- Definitional unfolding of `SimpleGraph.cliqueJoinIndep`. -/
theorem cliqueJoinIndep_def (k m : ℕ) :
    cliqueJoinIndep k m = (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin m)) := by
  rfl

/-- Decidable adjacency instance for `SimpleGraph.cliqueJoinIndep`. -/
instance instDecidableRelCliqueJoinIndepAdj (k m : ℕ) :
    DecidableRel (cliqueJoinIndep k m).Adj := by
  rw [cliqueJoinIndep_def]
  infer_instance

@[simp, grind =]
theorem cliqueJoinIndep_adj_inl {k m : ℕ} {i j : Fin k} :
    (cliqueJoinIndep k m).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by
  simp [cliqueJoinIndep_def]

@[simp]
theorem cliqueJoinIndep_adj_inr {k m : ℕ} {a b : Fin m} :
    ¬ (cliqueJoinIndep k m).Adj (Sum.inr a) (Sum.inr b) := by
  simp [cliqueJoinIndep_def]

@[simp, grind .]
theorem cliqueJoinIndep_adj_inl_inr (k m : ℕ) (i : Fin k) (a : Fin m) :
    (cliqueJoinIndep k m).Adj (Sum.inl i) (Sum.inr a) := by
  simp [cliqueJoinIndep_def]

@[simp, grind .]
theorem cliqueJoinIndep_adj_inr_inl (k m : ℕ) (a : Fin m) (i : Fin k) :
    (cliqueJoinIndep k m).Adj (Sum.inr a) (Sum.inl i) := by
  simp [cliqueJoinIndep_def]

/-- Exact edge count of `cliqueJoinIndep k m`: `k * m` cross-edges plus `k.choose 2` clique
edges. -/
theorem card_edgeFinset_cliqueJoinIndep (k m : ℕ) :
    (cliqueJoinIndep k m).edgeFinset.card = k * m + k.choose 2 := by
  let φ : cliqueJoinIndep k m ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin m)) :=
    ⟨Equiv.refl _, by intro x y; rw [cliqueJoinIndep_def]; rfl⟩
  rw [card_edgeFinset_congr φ, card_edgeFinset_join]
  have htop : (⊤ : SimpleGraph (Fin k)).edgeFinset.card = k.choose 2 := by
    simpa using card_edgeFinset_top_eq_card_choose_two (V := Fin k)
  rw [htop, Fintype.card_fin, Fintype.card_fin]
  have hbot : ∀ (inst : Fintype (⊥ : SimpleGraph (Fin m)).edgeSet),
      (@edgeFinset _ (⊥ : SimpleGraph (Fin m)) inst).card = 0 := by
    intro inst
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp
  rw [hbot]
  omega

/-- Twice the edge count of `cliqueJoinIndep k (n - k)` (for `k ≤ n`) equals
`2 * k * n - k * (k + 1)`, so its average degree is strictly less than `2 * k` when `1 ≤ k`. -/
theorem two_mul_card_edgeFinset_cliqueJoinIndep {k n : ℕ} (hkn : k ≤ n) :
    2 * (cliqueJoinIndep k (n - k)).edgeFinset.card = 2 * k * n - k * (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, (Nat.add_sub_of_le hkn).symm⟩
  rw [Nat.add_sub_cancel_left, card_edgeFinset_cliqueJoinIndep]
  have hc2 : 2 * k.choose 2 = k * (k - 1) := Nat.choose_two_right k ▸
    Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  cases k with
  | zero => simp
  | succ k' =>
    rw [Nat.mul_add, hc2, Nat.add_sub_cancel]
    have hdist : 2 * (k' + 1) * (k' + 1 + m) =
        (2 * ((k' + 1) * m) + (k' + 1) * k') + (k' + 1) * (k' + 2) := by
      calc 2 * (k' + 1) * (k' + 1 + m)
          = 2 * (k' + 1) * (k' + 1) + 2 * (k' + 1) * m := Nat.mul_add _ _ _
        _ = (k' + 1) * (2 * (k' + 1)) + 2 * ((k' + 1) * m) := by
            rw [Nat.mul_comm (2 * (k' + 1)) (k' + 1), Nat.mul_assoc 2 (k' + 1) m]
        _ = (k' + 1) * (k' + (k' + 2)) + 2 * ((k' + 1) * m) := by
            congr 2; omega
        _ = (k' + 1) * k' + (k' + 1) * (k' + 2) + 2 * ((k' + 1) * m) := by
            rw [Nat.mul_add]
        _ = (2 * ((k' + 1) * m) + (k' + 1) * k') + (k' + 1) * (k' + 2) := by omega
    rw [hdist, Nat.add_sub_cancel]

/-- Every separator `X` of `cliqueJoinIndep k m` contains the entire left `k`-clique
`Set.range Sum.inl`, because any left vertex outside `X` is universal to every other vertex of
`cliqueJoinIndep k m` (either directly or in at most two steps through it). -/
theorem mem_of_isSeparator_cliqueJoinIndep {k m : ℕ} {X : Set (Fin k ⊕ Fin m)}
    (hsep : IsSeparator (cliqueJoinIndep k m) X) (i : Fin k) :
    Sum.inl i ∈ X := by
  by_contra hi
  apply hsep
  intro u v
  have hadj_or_eq : ∀ z : (Xᶜ : Set (Fin k ⊕ Fin m)),
      z = ⟨Sum.inl i, hi⟩ ∨ ((cliqueJoinIndep k m).induce Xᶜ).Adj ⟨Sum.inl i, hi⟩ z := by
    rintro ⟨z, hz⟩
    rcases z with j | a
    · by_cases hij : j = i
      · subst hij; exact Or.inl rfl
      · exact Or.inr ((cliqueJoinIndep_adj_inl (k := k) (m := m)).mpr (Ne.symm hij))
    · exact Or.inr (cliqueJoinIndep_adj_inl_inr k m i a)
  have reach_from_i : ∀ z : (Xᶜ : Set (Fin k ⊕ Fin m)),
      ((cliqueJoinIndep k m).induce Xᶜ).Reachable ⟨Sum.inl i, hi⟩ z := by
    intro z
    rcases hadj_or_eq z with rfl | hadj
    · exact Reachable.refl _
    · exact hadj.reachable
  exact (reach_from_i u).symm.trans (reach_from_i v)

/-- For every separator `X` of `cliqueJoinIndep k m`, the induced subgraph
`(cliqueJoinIndep k m)[X]` has chromatic number at least `k`. -/
theorem le_chromaticNumber_induce_of_isSeparator_cliqueJoinIndep {k m : ℕ}
    {X : Set (Fin k ⊕ Fin m)} (hsep : IsSeparator (cliqueJoinIndep k m) X) :
    (k : ℕ∞) ≤ ((cliqueJoinIndep k m).induce X).chromaticNumber := by
  let f : (⊤ : SimpleGraph (Fin k)) →g (cliqueJoinIndep k m).induce X :=
    { toFun := fun i ↦ ⟨Sum.inl i, mem_of_isSeparator_cliqueJoinIndep hsep i⟩
      map_rel' := fun hij ↦ (cliqueJoinIndep_adj_inl (k := k) (m := m)).mpr hij }
  simpa using chromaticNumber_mono_of_hom f

/-- Sharpness witness for general `k`: `cliqueJoinIndep k m` never admits a separator of chromatic
number strictly less than `k` (and for `2 ≤ m`, `Set.range Sum.inl` is a separator of chromatic
number `k`). -/
theorem not_hasSmallChromaticCut_cliqueJoinIndep (k m : ℕ) :
    ¬ (cliqueJoinIndep k m).HasSmallChromaticCut k := by
  rintro ⟨X, hsep, hchi⟩
  exact (le_chromaticNumber_induce_of_isSeparator_cliqueJoinIndep hsep).not_gt hchi

/-- For `2 ≤ m`, the left `k`-clique `Set.range Sum.inl` separates `cliqueJoinIndep k m`. -/
theorem isSeparator_range_inl_cliqueJoinIndep {k m : ℕ} (hm : 2 ≤ m) :
    IsSeparator (cliqueJoinIndep k m) (Set.range Sum.inl) := by
  let a₀ : Fin m := ⟨0, by omega⟩
  let a₁ : Fin m := ⟨1, by omega⟩
  have ha₀ : Sum.inr a₀ ∉ Set.range (Sum.inl : Fin k → Fin k ⊕ Fin m) := by simp
  have ha₁ : Sum.inr a₁ ∉ Set.range (Sum.inl : Fin k → Fin k ⊕ Fin m) := by simp
  have hsub : (cliqueJoinIndep k m).neighborSet (Sum.inr a₀) ⊆ Set.range Sum.inl := by
    rintro (i | b) hadj
    · exact ⟨i, rfl⟩
    · rw [mem_neighborSet] at hadj
      exact (cliqueJoinIndep_adj_inr hadj).elim
  refine isSeparator_neighborSet hsub ha₀ ⟨Sum.inr a₁, ha₁, ?_⟩
  simp [a₀, a₁]

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` has exactly `n` edges. -/
theorem card_edgeFinset_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

/-- Base-case cycle witness (`k = 1`): `cycleGraph n` is preconnected for every `n`, and hence
admits no cut of chromatic number strictly less than `1`. -/
theorem not_hasSmallChromaticCut_one_cycleGraph (n : ℕ) :
    ¬ (cycleGraph n).HasSmallChromaticCut 1 := by
  rw [hasSmallChromaticCut_one_iff, not_not]
  exact preconnected_cycleGraph

end Witnesses

/-! ### 5. Chen–Yu's Stable Cut Theorem -/

section ChenYu

/-- Contracting an edge `{r, v}` into `r` on the vertex set `{v}ᶜ`: two distinct vertices
`x, y ∈ {v}ᶜ` are adjacent in `contractEdgeInto H r v` if and only if either `H.Adj x y`, or
`x = r` and `H.Adj v y`, or `y = r` and `H.Adj x v`. -/
private def contractEdgeInto {W : Type*} (H : SimpleGraph W) (r v : W) :
    SimpleGraph ({v}ᶜ : Set W) where
  Adj x y := x ≠ y ∧ (H.Adj x.1 y.1 ∨ (x.1 = r ∧ H.Adj v y.1) ∨ (y.1 = r ∧ H.Adj x.1 v))
  symm := ⟨by
    rintro x y ⟨hne, hadj | ⟨hxr, hvy⟩ | ⟨hyr, hxv⟩⟩
    · exact ⟨hne.symm, Or.inl hadj.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨hxr, hvy.symm⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨hyr, hxv.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- If `{r, v}` is an edge of `H`, then `{r}` separates `contractEdgeInto H r v` only when `{r, v}`
separates `H`, and every independent separator `Y` of `contractEdgeInto H r v` avoiding `r` lifts
via `Subtype.val '' Y` to an independent separator of `H` avoiding `r`. -/
private lemma contractEdgeInto_lifts {W : Type*} {H : SimpleGraph W} {r v : W}
    (hrv : H.Adj r v) :
    (IsSeparator (contractEdgeInto H r v) {⟨r, hrv.ne⟩} → IsSeparator H ({r, v} : Set W)) ∧
    (∀ {Y : Set ({v}ᶜ : Set W)},
      IsSeparator (contractEdgeInto H r v) Y →
      (contractEdgeInto H r v).IsIndepSet Y →
      ⟨r, hrv.ne⟩ ∉ Y →
      IsSeparator H (Subtype.val '' Y) ∧ H.IsIndepSet (Subtype.val '' Y) ∧
        r ∉ Subtype.val '' Y) := by
  classical
  let r' : ({v}ᶜ : Set W) := ⟨r, hrv.ne⟩
  refine ⟨fun hsep_r ↦ ?_, fun {Y} hYsep hYind hrY ↦ ?_⟩
  · rw [isSeparator_iff] at hsep_r ⊢
    intro hprec
    apply hsep_r
    intro a b
    have ha_rv : a.1.1 ∉ ({r, v} : Set W) := by
      rintro (har | hav)
      · exact a.2 (Set.mem_singleton_iff.mpr (Subtype.ext har))
      · exact a.1.2 hav
    have hb_rv : b.1.1 ∉ ({r, v} : Set W) := by
      rintro (hbr | hbv)
      · exact b.2 (Set.mem_singleton_iff.mpr (Subtype.ext hbr))
      · exact b.1.2 hbv
    obtain ⟨p⟩ := hprec ⟨a.1.1, ha_rv⟩ ⟨b.1.1, hb_rv⟩
    have walk_to_contract : ∀ {z₁ z₂ : (({r, v} : Set W)ᶜ : Set W)}
        (q : (H.induce ({r, v} : Set W)ᶜ).Walk z₁ z₂),
        ((contractEdgeInto H r v).induce ({r'} : Set ({v}ᶜ : Set W))ᶜ).Reachable
          ⟨⟨z₁.1, fun h ↦ z₁.2 (Or.inr h)⟩,
            fun h ↦ z₁.2 (Or.inl (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩
          ⟨⟨z₂.1, fun h ↦ z₂.2 (Or.inr h)⟩,
            fun h ↦ z₂.2 (Or.inl (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩ := by
      intro z₁ z₂ q
      induction q with
      | nil => exact Reachable.refl _
      | @cons x₁ x₂ _ h12 _ ihq =>
        have h12_val : H.Adj x₁.1 x₂.1 := h12
        have hne : (⟨x₁.1, fun h ↦ x₁.2 (Or.inr h)⟩ : ({v}ᶜ : Set W)) ≠
            ⟨x₂.1, fun h ↦ x₂.2 (Or.inr h)⟩ := fun h ↦
          h12_val.ne (congrArg (Subtype.val : ({v}ᶜ : Set W) → W) h)
        have hadj : ((contractEdgeInto H r v).induce ({r'} : Set ({v}ᶜ : Set W))ᶜ).Adj
            ⟨⟨x₁.1, fun h ↦ x₁.2 (Or.inr h)⟩,
              fun h ↦ x₁.2 (Or.inl (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩
            ⟨⟨x₂.1, fun h ↦ x₂.2 (Or.inr h)⟩,
              fun h ↦ x₂.2 (Or.inl (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩ :=
          ⟨hne, Or.inl h12_val⟩
        exact hadj.reachable.trans ihq
    simpa using walk_to_contract p
  · have hr_not_img : r ∉ Subtype.val '' Y := by
      rintro ⟨y, hy, hyr⟩
      have hy_eq : y = r' := Subtype.ext hyr
      rw [hy_eq] at hy
      exact hrY hy
    refine ⟨?_, ?_, hr_not_img⟩
    · rw [isSeparator_iff] at hYsep ⊢
      intro hprec
      apply hYsep
      let π : W → ({v}ᶜ : Set W) := fun z ↦ if hz : z = v then r' else ⟨z, hz⟩
      have hπ_of_ne : ∀ {z : W} (hz : z ≠ v), π z = ⟨z, hz⟩ := by
        intro z hz
        dsimp only [π]
        split_ifs with h
        · exact (hz h).elim
        · rfl
      have hπ_v : π v = r' := by
        dsimp only [π]
        split_ifs with h
        · rfl
        · exact (h rfl).elim
      have hπ_not_Y : ∀ {z : W}, z ∉ Subtype.val '' Y → π z ∉ Y := by
        intro z hz
        by_cases hzv : z = v
        · subst hzv; rw [hπ_v]; exact hrY
        · rw [hπ_of_ne hzv]; exact fun hY ↦ hz ⟨⟨z, hzv⟩, hY, rfl⟩
      have hπ_step : ∀ {x y : W}, H.Adj x y →
          π x = π y ∨ (contractEdgeInto H r v).Adj (π x) (π y) := by
        intro x y hxy
        by_cases hEq : π x = π y
        · exact Or.inl hEq
        · refine Or.inr ⟨hEq, ?_⟩
          by_cases hxv : x = v <;> by_cases hyv : y = v
          · exact (hxy.ne (hxv.trans hyv.symm)).elim
          · subst hxv; rw [hπ_v, hπ_of_ne hyv]; exact Or.inr (Or.inl ⟨rfl, hxy⟩)
          · subst hyv; rw [hπ_of_ne hxv, hπ_v]; exact Or.inr (Or.inr ⟨rfl, hxy⟩)
          · rw [hπ_of_ne hxv, hπ_of_ne hyv]; exact Or.inl hxy
      intro a b
      have ha_img : a.1.1 ∉ Subtype.val '' Y := fun ⟨y, hy, hya⟩ ↦
        a.2 ((Subtype.ext hya : y = a.1) ▸ hy)
      have hb_img : b.1.1 ∉ Subtype.val '' Y := fun ⟨y, hy, hyb⟩ ↦
        b.2 ((Subtype.ext hyb : y = b.1) ▸ hy)
      obtain ⟨p⟩ := hprec ⟨a.1.1, ha_img⟩ ⟨b.1.1, hb_img⟩
      have walk_map : ∀ {z₁ z₂ : ((Subtype.val '' Y)ᶜ : Set W)}
          (q : (H.induce (Subtype.val '' Y)ᶜ).Walk z₁ z₂),
          ((contractEdgeInto H r v).induce Yᶜ).Reachable
            ⟨π z₁.1, hπ_not_Y z₁.2⟩ ⟨π z₂.1, hπ_not_Y z₂.2⟩ := by
        intro z₁ z₂ q
        induction q with
        | nil => exact Reachable.refl _
        | @cons x₁ x₂ _ h12 _ ihq =>
          rcases hπ_step h12 with hEq | hadj
          · have hsub : (⟨π x₁.1, hπ_not_Y x₁.2⟩ : (Yᶜ : Set ({v}ᶜ : Set W))) =
                ⟨π x₂.1, hπ_not_Y x₂.2⟩ := Subtype.ext hEq
            exact hsub ▸ ihq
          · have hadj' : ((contractEdgeInto H r v).induce Yᶜ).Adj
                ⟨π x₁.1, hπ_not_Y x₁.2⟩ ⟨π x₂.1, hπ_not_Y x₂.2⟩ := hadj
            exact hadj'.reachable.trans ihq
      have hreach := walk_map p
      have ha_eq : (⟨π a.1.1, hπ_not_Y ha_img⟩ : (Yᶜ : Set ({v}ᶜ : Set W))) = a :=
        Subtype.ext (hπ_of_ne a.1.2)
      have hb_eq : (⟨π b.1.1, hπ_not_Y hb_img⟩ : (Yᶜ : Set ({v}ᶜ : Set W))) = b :=
        Subtype.ext (hπ_of_ne b.1.2)
      rwa [ha_eq, hb_eq] at hreach
    · rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩ hxy hadj
      have hne' : x' ≠ y' := Subtype.coe_ne_coe.mp hxy
      exact hYind hx' hy' hne' ⟨hne', Or.inl hadj⟩

/-- If `{r, v, w}` is a triangle in `H`, contracting `{r, v}` into `r` removes at least the two
edges `s(r, v)` and `s(v, w)` from `H.edgeFinset`. -/
private lemma card_edgeFinset_contractEdgeInto_add_two_le {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r v w : W}
    (hrv : H.Adj r v) (hrw : H.Adj r w) (hvw : H.Adj v w)
    [DecidableRel (contractEdgeInto H r v).Adj] :
    (contractEdgeInto H r v).edgeFinset.card + 2 ≤ H.edgeFinset.card := by
  classical
  let D : Finset (Sym2 W) := {s(r, v), s(v, w)}
  have hD_card : D.card = 2 := by
    refine Finset.card_pair fun h ↦ ?_
    rw [Sym2.eq_iff] at h
    rcases h with ⟨hrv_eq, _⟩ | ⟨hrw_eq, _⟩
    · exact hrv.ne hrv_eq
    · exact hrw.ne hrw_eq
  have hD_sub : D ⊆ H.edgeFinset := by
    intro e he
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_edgeFinset.mpr hrv
    · exact mem_edgeFinset.mpr hvw
  let S : Finset (Sym2 W) := H.edgeFinset \ D
  let ψ_pair : ({v}ᶜ : Set W) → ({v}ᶜ : Set W) → Sym2 W := fun x y ↦
    if H.Adj x.1 y.1 then s(x.1, y.1)
    else if x.1 = r then s(v, y.1)
    else if y.1 = r then s(x.1, v)
    else s(x.1, y.1)
  have hψ_symm : ∀ x y, ψ_pair x y = ψ_pair y x := by
    intro x y
    dsimp only [ψ_pair]
    by_cases hxy : H.Adj x.1 y.1
    · have hyx : H.Adj y.1 x.1 := hxy.symm
      rw [ite_eq_left_iff.mpr fun h ↦ (h hxy).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hyx).elim, Sym2.eq_swap]
    · have hyx : ¬ H.Adj y.1 x.1 := fun h ↦ hxy h.symm
      rw [ite_eq_right_iff.mpr fun h ↦ (hxy h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hyx h).elim]
      by_cases hxr : x.1 = r <;> by_cases hyr : y.1 = r
      · simp [hxr, hyr]
      · simp [hxr, hyr, Sym2.eq_swap]
      · simp [hxr, hyr, Sym2.eq_swap]
      · simp [hxr, hyr, Sym2.eq_swap]
  let ψ : Sym2 ({v}ᶜ : Set W) → Sym2 W := Sym2.lift ⟨ψ_pair, hψ_symm⟩
  have hψ_mem : ∀ e ∈ (contractEdgeInto H r v).edgeFinset, ψ e ∈ S := by
    rintro ⟨x, y⟩ he
    have hadj : (contractEdgeInto H r v).Adj x y := mem_edgeFinset.mp he
    have hx_ne_v : x.1 ≠ v := x.2
    have hy_ne_v : y.1 ≠ v := y.2
    change ψ_pair x y ∈ S
    dsimp only [ψ_pair]
    by_cases hxy : H.Adj x.1 y.1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hxy).elim]
      refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hxy, ?_⟩
      intro hmemD
      simp only [D, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmemD
      rcases hmemD with (⟨_, hyv⟩ | ⟨hxv, _⟩) | (⟨hxv, _⟩ | ⟨_, hyv⟩)
      · exact hy_ne_v hyv
      · exact hx_ne_v hxv
      · exact hx_ne_v hxv
      · exact hy_ne_v hyv
    · rw [ite_eq_right_iff.mpr fun h ↦ (hxy h).elim]
      rcases hadj.2 with h | ⟨hxr, hvy⟩ | ⟨hyr, hxv⟩
      · exact (hxy h).elim
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hxr).elim]
        have hy_ne_w : y.1 ≠ w := fun hyw ↦ hxy (hxr ▸ hyw ▸ hrw)
        have hy_ne_r : y.1 ≠ r := fun hyr ↦ hadj.1 (Subtype.ext (hxr.trans hyr.symm))
        refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hvy, ?_⟩
        intro hmemD
        rcases Finset.mem_insert.mp hmemD with h1 | h2
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨hvr, _⟩ | ⟨_, hyr'⟩
          · exact hrv.ne' hvr
          · exact hy_ne_r hyr'
        · rw [Finset.mem_singleton, Sym2.eq_iff] at h2
          rcases h2 with ⟨_, hyw⟩ | ⟨_, hy_eq_v⟩
          · exact hy_ne_w hyw
          · exact hy_ne_v hy_eq_v
      · have hxr : x.1 ≠ r := fun hxr ↦ hadj.1 (Subtype.ext (hxr.trans hyr.symm))
        rw [ite_eq_right_iff.mpr fun h ↦ (hxr h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hyr).elim]
        have hx_ne_w : x.1 ≠ w := fun hxw ↦ hxy (hyr ▸ hxw ▸ hrw.symm)
        refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hxv, ?_⟩
        intro hmemD
        simp only [D, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmemD
        rcases hmemD with (⟨hxr', _⟩ | ⟨hxv', _⟩) | (⟨hxv', _⟩ | ⟨hxw, _⟩)
        · exact hxr hxr'
        · exact hx_ne_v hxv'
        · exact hx_ne_v hxv'
        · exact hx_ne_w hxw
  let f : (contractEdgeInto H r v).edgeFinset → S := fun ⟨e, he⟩ ↦ ⟨ψ e, hψ_mem e he⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq
    apply Subtype.ext
    have hval : ψ_pair x₁ y₁ = ψ_pair x₂ y₂ := Subtype.ext_iff.mp heq
    have hadj₁ : (contractEdgeInto H r v).Adj x₁ y₁ := mem_edgeFinset.mp h₁
    have hadj₂ : (contractEdgeInto H r v).Adj x₂ y₂ := mem_edgeFinset.mp h₂
    have key : ∀ a b (hab : (contractEdgeInto H r v).Adj a b),
        (H.Adj a.1 b.1 ∧ ψ_pair a b = s(a.1, b.1) ∧ v ∉ ψ_pair a b) ∨
        (∃ z : ({v}ᶜ : Set W), s(a, b) = s(⟨r, hrv.ne⟩, z) ∧ ψ_pair a b = s(v, z.1) ∧
          v ∈ ψ_pair a b) := by
      intro a b hab
      have ha_ne_v : a.1 ≠ v := a.2
      have hb_ne_v : b.1 ≠ v := b.2
      by_cases hH : H.Adj a.1 b.1
      · left
        have hψab : ψ_pair a b = s(a.1, b.1) := ite_eq_left_iff.mpr fun h ↦ (h hH).elim
        refine ⟨hH, hψab, ?_⟩
        rw [hψab, Sym2.mem_iff, not_or]
        exact ⟨ha_ne_v.symm, hb_ne_v.symm⟩
      · right
        rcases hab.2 with h | ⟨har, _⟩ | ⟨hbr, _⟩
        · exact (hH h).elim
        · have hψab : ψ_pair a b = s(v, b.1) := by
            dsimp only [ψ_pair]
            rw [ite_eq_right_iff.mpr fun h ↦ (hH h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h har).elim]
          refine ⟨b, ?_, hψab, by rw [hψab]; simp⟩
          rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext har, rfl⟩
        · have har : a.1 ≠ r := fun har ↦ hab.1 (Subtype.ext (har.trans hbr.symm))
          have hψab : ψ_pair a b = s(v, a.1) := by
            dsimp only [ψ_pair]
            rw [ite_eq_right_iff.mpr fun h ↦ (hH h).elim,
              ite_eq_right_iff.mpr fun h ↦ (har h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hbr).elim, Sym2.eq_swap]
          refine ⟨a, ?_, hψab, by rw [hψab]; simp⟩
          rw [Sym2.eq_iff]; right; exact ⟨rfl, Subtype.ext hbr⟩
    rcases key x₁ y₁ hadj₁ with ⟨_, hm₁, hv₁⟩ | ⟨z₁, he₁, hm₁, hv₁⟩ <;>
      rcases key x₂ y₂ hadj₂ with ⟨_, hm₂, hv₂⟩ | ⟨z₂, he₂, hm₂, hv₂⟩
    · rw [hm₁, hm₂] at hval
      exact Sym2.map.injective Subtype.val_injective hval
    · exact (hv₁ (hval ▸ hv₂)).elim
    · exact (hv₂ (hval.symm ▸ hv₁)).elim
    · rw [hm₁, hm₂, Sym2.eq_iff] at hval
      have hz_eq : z₁ = z₂ := by
        apply Subtype.ext
        rcases hval with ⟨_, hz⟩ | ⟨hvz, _⟩
        · exact hz
        · have hz₂_ne_v : z₂.1 ≠ v := z₂.2
          exact (hz₂_ne_v hvz.symm).elim
      change s(x₁, y₁) = s(x₂, y₂)
      rw [he₁, he₂, hz_eq]
  have hle : Fintype.card (contractEdgeInto H r v).edgeFinset ≤ Fintype.card S :=
    Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_coe] at hle
  have hsdiff : S.card + D.card = H.edgeFinset.card := Finset.card_sdiff_add_card_eq_card hD_sub
  omega

/-- Clique-cutset decomposition across a 2-vertex clique separator `{u, v}` (`H.Adj u v`):
partitioning `W \ {u, v}` into one connected component and its nonempty complement yields subsets
`V₁, V₂ ⊆ W` with `V₁ ∪ V₂ = Set.univ`, `V₁ ∩ V₂ = {u, v}`, strict non-boundary witnesses on both
sides, no cross-edges outside `{u, v}`, and lifting of independent (and singleton) separators from
either `H.induce Vᵢ` to `H`. -/
private lemma two_clique_separator_reduction {W : Type*} {H : SimpleGraph W} {u v : W}
    (huv : H.Adj u v) (hsep : IsSeparator H ({u, v} : Set W)) :
    ∃ V₁ V₂ : Set W,
      u ∈ V₁ ∧ v ∈ V₁ ∧ u ∈ V₂ ∧ v ∈ V₂ ∧
      V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = ({u, v} : Set W) ∧
      (∃ c₁ ∈ V₁, c₁ ∉ ({u, v} : Set W)) ∧
      (∃ c₂ ∈ V₂, c₂ ∉ ({u, v} : Set W)) ∧
      (∀ x ∈ V₁, ∀ y ∈ V₂, x ∉ ({u, v} : Set W) → y ∉ ({u, v} : Set W) → ¬ H.Adj x y) ∧
      (∀ (Vi : Set W), (Vi = V₁ ∨ Vi = V₂) →
        ∀ {Y : Set Vi}, IsSeparator (H.induce Vi) Y → (H.induce Vi).IsIndepSet Y →
          IsSeparator H (Subtype.val '' Y) ∧ H.IsIndepSet (Subtype.val '' Y)) := by
  classical
  rw [isSeparator_iff_exists_not_reachable] at hsep
  obtain ⟨c₁, c₂, hnot_reach⟩ := hsep
  let C₀ : Set (({u, v} : Set W)ᶜ : Set W) :=
    {z | (H.induce ({u, v} : Set W)ᶜ).Reachable c₁ z}
  let V₁ : Set W := (Subtype.val '' C₀) ∪ ({u, v} : Set W)
  let V₂ : Set W := (Subtype.val '' C₀ᶜ) ∪ ({u, v} : Set W)
  have hc₁C₀ : c₁ ∈ C₀ := Reachable.refl c₁
  have hc₂C₀ : c₂ ∉ C₀ := hnot_reach
  have hcross :
      ∀ x ∈ V₁, ∀ y ∈ V₂, x ∉ ({u, v} : Set W) → y ∉ ({u, v} : Set W) → ¬ H.Adj x y := by
    intro x hx y hy hx_uv hy_uv hxy
    rcases hx with ⟨x', hx'C₀, rfl⟩ | hx_uv'
    · rcases hy with ⟨y', hy'C₀, rfl⟩ | hy_uv'
      · have hadj' : (H.induce ({u, v} : Set W)ᶜ).Adj x' y' := hxy
        exact hy'C₀ (hx'C₀.trans hadj'.reachable)
      · exact (hy_uv hy_uv').elim
    · exact (hx_uv hx_uv').elim
  have hunion : V₁ ∪ V₂ = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    by_cases hz : z ∈ ({u, v} : Set W)
    · exact Or.inl (Or.inr hz)
    · by_cases hzc : (⟨z, hz⟩ : (({u, v} : Set W)ᶜ : Set W)) ∈ C₀
      · exact Or.inl (Or.inl ⟨⟨z, hz⟩, hzc, rfl⟩)
      · exact Or.inr (Or.inl ⟨⟨z, hz⟩, hzc, rfl⟩)
  have hinter : V₁ ∩ V₂ = ({u, v} : Set W) := by
    ext z
    refine ⟨fun ⟨hz1, hz2⟩ ↦ ?_, fun hz ↦ ⟨Or.inr hz, Or.inr hz⟩⟩
    by_contra hz_not
    rcases hz1 with ⟨x', hx', hxz⟩ | hz_uv
    · rcases hz2 with ⟨y', hy', hyz⟩ | hz_uv
      · have hxy : x' = y' := Subtype.ext (hxz.trans hyz.symm)
        exact hy' (hxy ▸ hx')
      · exact hz_not hz_uv
    · exact hz_not hz_uv
  have lift_from_side : ∀ (Vi Vo : Set W),
      u ∈ Vi → v ∈ Vi → Vi ∪ Vo = Set.univ →
      (∀ x ∈ Vi, ∀ y ∈ Vo, x ∉ ({u, v} : Set W) → y ∉ ({u, v} : Set W) → ¬ H.Adj x y) →
      ∀ {Y : Set Vi}, IsSeparator (H.induce Vi) Y → (H.induce Vi).IsIndepSet Y →
        IsSeparator H (Subtype.val '' Y) ∧ H.IsIndepSet (Subtype.val '' Y) := by
    intro Vi Vo huVi hvVi hUV hno_cross Y hYsep hYind
    refine ⟨?_, ?_⟩
    · rw [isSeparator_iff] at hYsep ⊢
      intro hprecH
      apply hYsep
      intro a b
      have ha_img : a.1.1 ∉ Subtype.val '' Y := fun ⟨y, hy, hya⟩ ↦
        a.2 ((Subtype.ext hya : y = a.1) ▸ hy)
      have hb_img : b.1.1 ∉ Subtype.val '' Y := fun ⟨y, hy, hyb⟩ ↦
        b.2 ((Subtype.ext hyb : y = b.1) ▸ hy)
      have huv_out : ⟨u, huVi⟩ ∉ Y ∨ ⟨v, hvVi⟩ ∉ Y := by
        by_contra! hboth
        exact hYind hboth.1 hboth.2 (Subtype.coe_ne_coe.mp huv.ne) huv
      obtain ⟨b₀, hb₀_uv, hb₀_Vi, hb₀_notY⟩ :
          ∃ b₀ : W, b₀ ∈ ({u, v} : Set W) ∧ b₀ ∈ Vi ∧
            ∀ (hb : b₀ ∈ Vi), (⟨b₀, hb⟩ : Vi) ∉ Y := by
        rcases huv_out with huY | hvY
        · exact ⟨u, Or.inl rfl, huVi, fun _ ↦ huY⟩
        · exact ⟨v, Or.inr rfl, hvVi, fun _ ↦ hvY⟩
      let ρ : ((Subtype.val '' Y)ᶜ : Set W) → (Yᶜ : Set Vi) := fun z ↦
        if hzVi : z.1 ∈ Vi then
          ⟨⟨z.1, hzVi⟩, fun hY ↦ z.2 ⟨⟨z.1, hzVi⟩, hY, rfl⟩⟩
        else
          ⟨⟨b₀, hb₀_Vi⟩, hb₀_notY hb₀_Vi⟩
      have hρ_of_mem : ∀ (z : ((Subtype.val '' Y)ᶜ : Set W)) (hzVi : z.1 ∈ Vi),
          ρ z = ⟨⟨z.1, hzVi⟩, fun hY ↦ z.2 ⟨⟨z.1, hzVi⟩, hY, rfl⟩⟩ := by
        intro z hzVi
        dsimp only [ρ]
        split_ifs
        rfl
      have hρ_of_notMem : ∀ (z : ((Subtype.val '' Y)ᶜ : Set W)), z.1 ∉ Vi →
          ρ z = ⟨⟨b₀, hb₀_Vi⟩, hb₀_notY hb₀_Vi⟩ := by
        intro z hzVi
        dsimp only [ρ]
        split_ifs
        rfl
      have hρ_step : ∀ {x y : ((Subtype.val '' Y)ᶜ : Set W)},
          (H.induce (Subtype.val '' Y)ᶜ).Adj x y →
          ((H.induce Vi).induce Yᶜ).Reachable (ρ x) (ρ y) := by
        intro x y hxy
        by_cases hxVi : x.1 ∈ Vi <;> by_cases hyVi : y.1 ∈ Vi
        · rw [hρ_of_mem x hxVi, hρ_of_mem y hyVi]
          exact Adj.reachable hxy
        · rw [hρ_of_mem x hxVi, hρ_of_notMem y hyVi]
          have hyVo : y.1 ∈ Vo := (hUV ▸ Set.mem_univ y.1).resolve_left hyVi
          have hy_not_uv : y.1 ∉ ({u, v} : Set W) := fun hy_uv ↦
            hyVi (by rcases hy_uv with rfl | rfl; exacts [huVi, hvVi])
          have hx_uv : x.1 ∈ ({u, v} : Set W) := by
            by_contra hx_not_uv
            exact hno_cross x.1 hxVi y.1 hyVo hx_not_uv hy_not_uv hxy
          by_cases hxb₀ : x.1 = b₀
          · have hsub : (⟨⟨x.1, hxVi⟩, fun hY ↦ x.2 ⟨⟨x.1, hxVi⟩, hY, rfl⟩⟩ : (Yᶜ : Set Vi)) =
                ⟨⟨b₀, hb₀_Vi⟩, hb₀_notY hb₀_Vi⟩ := by ext; exact hxb₀
            rw [hsub]
          · have hadj_b₀ : H.Adj x.1 b₀ := by
              rcases hx_uv with rfl | rfl <;> rcases hb₀_uv with rfl | rfl
              · exact (hxb₀ rfl).elim
              · exact huv
              · exact huv.symm
              · exact (hxb₀ rfl).elim
            exact Adj.reachable hadj_b₀
        · rw [hρ_of_notMem x hxVi, hρ_of_mem y hyVi]
          have hxVo : x.1 ∈ Vo := (hUV ▸ Set.mem_univ x.1).resolve_left hxVi
          have hx_not_uv : x.1 ∉ ({u, v} : Set W) := fun hx_uv ↦
            hxVi (by rcases hx_uv with rfl | rfl; exacts [huVi, hvVi])
          have hy_uv : y.1 ∈ ({u, v} : Set W) := by
            by_contra hy_not_uv
            exact hno_cross y.1 hyVi x.1 hxVo hy_not_uv hx_not_uv hxy.symm
          by_cases hyb₀ : y.1 = b₀
          · have hsub : (⟨⟨b₀, hb₀_Vi⟩, hb₀_notY hb₀_Vi⟩ : (Yᶜ : Set Vi)) =
                ⟨⟨y.1, hyVi⟩, fun hY ↦ y.2 ⟨⟨y.1, hyVi⟩, hY, rfl⟩⟩ := by ext; exact hyb₀.symm
            rw [hsub]
          · have hadj_b₀ : H.Adj b₀ y.1 := by
              rcases hb₀_uv with rfl | rfl <;> rcases hy_uv with rfl | rfl
              · exact (hyb₀ rfl).elim
              · exact huv
              · exact huv.symm
              · exact (hyb₀ rfl).elim
            exact Adj.reachable hadj_b₀
        · rw [hρ_of_notMem x hxVi, hρ_of_notMem y hyVi]
      obtain ⟨p⟩ := hprecH ⟨a.1.1, ha_img⟩ ⟨b.1.1, hb_img⟩
      have walk_proj : ∀ {z₁ z₂ : ((Subtype.val '' Y)ᶜ : Set W)}
          (q : (H.induce (Subtype.val '' Y)ᶜ).Walk z₁ z₂),
          ((H.induce Vi).induce Yᶜ).Reachable (ρ z₁) (ρ z₂) := by
        intro z₁ z₂ q
        induction q with
        | nil => exact Reachable.refl _
        | @cons x₁ x₂ _ h12 _ ihq => exact (hρ_step h12).trans ihq
      have hreach := walk_proj p
      have ha_eq : ρ ⟨a.1.1, ha_img⟩ = a := by
        rw [hρ_of_mem ⟨a.1.1, ha_img⟩ a.1.2]
      have hb_eq : ρ ⟨b.1.1, hb_img⟩ = b := by
        rw [hρ_of_mem ⟨b.1.1, hb_img⟩ b.1.2]
      rwa [ha_eq, hb_eq] at hreach
    · rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩ hxy hadj
      exact hYind hx' hy' (Subtype.coe_ne_coe.mp hxy) hadj
  refine ⟨V₁, V₂, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inr (Or.inl rfl),
    Or.inr (Or.inr rfl), hunion, hinter,
    ⟨c₁.1, Or.inl ⟨c₁, hc₁C₀, rfl⟩, c₁.2⟩,
    ⟨c₂.1, Or.inl ⟨c₂, hc₂C₀, rfl⟩, c₂.2⟩, hcross, ?_⟩
  intro Vi hVi Y hYsep hYind
  rcases hVi with rfl | rfl
  · exact lift_from_side V₁ V₂ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hunion hcross
      hYsep hYind
  · exact lift_from_side V₂ V₁ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      (Set.union_comm V₁ V₂ ▸ hunion)
      (fun x hx y hy hxu hyu hxy ↦ hcross y hy x hx hyu hxu hxy.symm) hYsep hYind

/-- Rooted **Chen–Yu Lemma**: for every finite simple graph `H` on `n` vertices with
`H.edgeFinset.card < 2 * n - 3` and every root vertex `r`, either `{r}` separates `H` or `H` admits
an independent separator avoiding `r`. -/
private theorem isSeparator_singleton_or_exists_isIndepSet_separator_notMem.{u}
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hedges : G.edgeFinset.card < 2 * Fintype.card V - 3) (r : V) :
    IsSeparator G {r} ∨ ∃ X : Set V, IsSeparator G X ∧ G.IsIndepSet X ∧ r ∉ X := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.edgeFinset.card < 2 * n - 3 → ∀ r : W,
      IsSeparator H {r} ∨ ∃ X : Set W, IsSeparator H X ∧ H.IsIndepSet X ∧ r ∉ X from
    hmain (Fintype.card V) G rfl hedges r
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ hcard hedges' r
    by_contra hno
    have hnot_sep_r : ¬ IsSeparator H {r} := fun h ↦ hno (Or.inl h)
    have hnot_avoid : ∀ X : Set W, IsSeparator H X → H.IsIndepSet X → r ∉ X → False :=
      fun X h1 h2 h3 ↦ hno (Or.inr ⟨X, h1, h2, h3⟩)
    have hn2 : 2 ≤ n := by omega
    have hprec : H.Preconnected := by
      by_contra hnp
      exact hnot_avoid ∅ (isSeparator_empty_iff.mpr hnp) (Set.pairwise_empty _)
        (Set.notMem_empty r)
    have hn3 : 3 ≤ n := by
      by_contra! hlt
      have hlt1 : H.edgeFinset.card < Fintype.card W - 1 := by omega
      exact not_preconnected_of_card_edgeFinset_lt (by omega) hlt1 hprec
    have hno_cut_vert : ∀ c : W, ¬ IsSeparator H {c} := by
      intro c hc
      by_cases hcr : c = r
      · exact hnot_sep_r (hcr ▸ hc)
      · exact hnot_avoid {c} hc (Set.subsingleton_singleton.pairwise _)
          (fun h ↦ hcr (Set.mem_singleton_iff.mp h).symm)
    have hn4 : 4 ≤ n := by
      by_contra! hlt4
      have hn_eq3 : Fintype.card W = 3 := by omega
      have hex_deg2 : ∃ c : W, 2 ≤ H.degree c := by
        by_contra! hall1
        have hsum : ∑ x : W, H.degree x ≤ 3 := by
          have hall1_le : ∀ x : W, H.degree x ≤ 1 := fun x ↦ Nat.lt_succ_iff.mp (hall1 x)
          simpa [Finset.sum_const, Finset.card_univ, hn_eq3] using
            Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hall1_le x
        rw [H.sum_degrees_eq_twice_card_edges] at hsum
        exact not_preconnected_of_card_edgeFinset_lt (by omega) (by omega) hprec
      obtain ⟨c, hc2⟩ := hex_deg2
      have hcard_compl : (({c} : Finset W)ᶜ).card = 2 := by
        rw [Finset.card_compl, Finset.card_singleton, hn_eq3]
      obtain ⟨a, b, hab_ne, hab_eq⟩ := Finset.card_eq_two.mp hcard_compl
      have hac : a ≠ c := by
        have ha : a ∈ ({c} : Finset W)ᶜ := by rw [hab_eq]; simp
        simpa using ha
      have hbc : b ≠ c := by
        have hb : b ∈ ({c} : Finset W)ᶜ := by rw [hab_eq]; simp
        simpa using hb
      have hnot_ab : ¬ H.Adj a b := by
        intro hab_adj
        have hsub : {s(a, b), s(c, a), s(c, b)} ⊆ H.edgeFinset := by
          have hnb_sub : H.neighborFinset c ⊆ {a, b} := by
            intro z hz
            rw [← hab_eq, Finset.mem_compl, Finset.mem_singleton]
            exact ((H.mem_neighborFinset c z).mp hz).ne'
          have hnb_eq : H.neighborFinset c = {a, b} :=
            Finset.eq_of_subset_of_card_le hnb_sub (by
              rw [Finset.card_pair hab_ne, H.card_neighborFinset_eq_degree]; exact hc2)
          have hca : H.Adj c a := (H.mem_neighborFinset c a).mp (by rw [hnb_eq]; simp)
          have hcb : H.Adj c b := (H.mem_neighborFinset c b).mp (by rw [hnb_eq]; simp)
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact mem_edgeFinset.mpr hab_adj
          · exact mem_edgeFinset.mpr hca
          · exact mem_edgeFinset.mpr hcb
        have h3 : ({s(a, b), s(c, a), s(c, b)} : Finset (Sym2 W)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · intro h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, rfl⟩ | ⟨hcb, _⟩
            · exact hab_ne rfl
            · exact hbc.symm hcb
          · intro hmem
            simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
            rcases hmem with (⟨hac', _⟩ | ⟨_, hbc'⟩) | (⟨hac', _⟩ | ⟨_, hbc'⟩)
            · exact hac hac'
            · exact hbc hbc'
            · exact hac hac'
            · exact hbc hbc'
        have hle := Finset.card_le_card hsub
        omega
      apply hno_cut_vert c
      rw [isSeparator_iff_exists_not_reachable]
      refine ⟨⟨a, hac⟩, ⟨b, hbc⟩, ?_⟩
      rintro ⟨p⟩
      cases p with
      | nil => exact hab_ne rfl
      | @cons _ z _ hadj _ =>
        have hadj_val : H.Adj a z.1 := hadj
        have hzb : z.1 = b := by
          have hz : z.1 ∈ ({c} : Finset W)ᶜ :=
            Finset.mem_compl.mpr (Finset.notMem_singleton.mpr z.2)
          rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hz
          exact hz.resolve_left hadj_val.ne'
        exact hnot_ab (hzb ▸ hadj_val)
    -- Step 4: Rule out any 2-vertex clique separator `{u, v}` (`H.Adj u v`).
    have hno_two_clique_sep : ∀ u v : W, H.Adj u v → ¬ IsSeparator H ({u, v} : Set W) := by
      intro u v huv hsep
      obtain ⟨V₁, V₂, hu1, hv1, hu2, hv2, hUV, hIV, ⟨c₁, hc₁1, hc₁_uv⟩, ⟨c₂, hc₂2, hc₂_uv⟩,
        _, hlift⟩ := two_clique_separator_reduction huv hsep
      have hcard_V₁ : Fintype.card V₁ = V₁.toFinset.card := by simp
      have hcard_V₂ : Fintype.card V₂ = V₂.toFinset.card := by simp
      have hcard_sum : Fintype.card V₁ + Fintype.card V₂ = n + 2 := by
        have hu_iv := Finset.card_union_add_card_inter V₁.toFinset V₂.toFinset
        have huniv_eq : V₁.toFinset ∪ V₂.toFinset = Finset.univ := by
          ext z; simpa [Set.mem_toFinset] using congrArg (z ∈ ·) hUV
        have hinter_eq : V₁.toFinset ∩ V₂.toFinset = {u, v} := by
          ext z; simpa [Set.mem_toFinset] using congrArg (z ∈ ·) hIV
        rw [huniv_eq, hinter_eq, Finset.card_univ, hcard, Finset.card_pair huv.ne] at hu_iv
        rw [hcard_V₁, hcard_V₂]
        exact hu_iv.symm
      have hc₁_not2 : c₁ ∉ V₂ := fun hc₁2 ↦ hc₁_uv (hIV ▸ ⟨hc₁1, hc₁2⟩)
      have hc₂_not1 : c₂ ∉ V₁ := fun hc₂1 ↦ hc₂_uv (hIV ▸ ⟨hc₂1, hc₂2⟩)
      have hV₁_lt : Fintype.card V₁ < n := by
        rw [hcard_V₁, ← hcard, ← Finset.card_univ]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
        intro h
        have hc₂_mem : c₂ ∈ V₁.toFinset := by rw [h]; exact Finset.mem_univ c₂
        exact hc₂_not1 (Set.mem_toFinset.mp hc₂_mem)
      have hV₂_lt : Fintype.card V₂ < n := by
        rw [hcard_V₂, ← hcard, ← Finset.card_univ]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
        intro h
        have hc₁_mem : c₁ ∈ V₂.toFinset := by rw [h]; exact Finset.mem_univ c₁
        exact hc₁_not2 (Set.mem_toFinset.mp hc₁_mem)
      let E₁ : Finset (Sym2 W) := (H.induce V₁).edgeFinset.image (Sym2.map Subtype.val)
      let E₂ : Finset (Sym2 W) := (H.induce V₂).edgeFinset.image (Sym2.map Subtype.val)
      have hE₁_card : E₁.card = (H.induce V₁).edgeFinset.card :=
        Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
      have hE₂_card : E₂.card = (H.induce V₂).edgeFinset.card :=
        Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
      have hE_union : E₁ ∪ E₂ ⊆ H.edgeFinset := by
        intro e he
        rcases Finset.mem_union.mp he with he1 | he2
        · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he1
          have hadj : H.Adj a.1 b.1 := mem_edgeFinset.mp hab
          exact mem_edgeFinset.mpr hadj
        · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he2
          have hadj : H.Adj a.1 b.1 := mem_edgeFinset.mp hab
          exact mem_edgeFinset.mpr hadj
      have hE_inter : E₁ ∩ E₂ ⊆ {s(u, v)} := by
        intro e he
        obtain ⟨he1, he2⟩ := Finset.mem_inter.mp he
        obtain ⟨⟨a₁, b₁⟩, hab₁, heq₁⟩ := Finset.mem_image.mp he1
        obtain ⟨⟨a₂, b₂⟩, _, heq₂⟩ := Finset.mem_image.mp he2
        have hadj₁ : H.Adj a₁.1 b₁.1 := mem_edgeFinset.mp hab₁
        have hpair : (s(a₁.1, b₁.1) : Sym2 W) = s(a₂.1, b₂.1) := heq₁.trans heq₂.symm
        have ha₁_iv : a₁.1 ∈ V₁ ∩ V₂ := by
          refine ⟨a₁.2, ?_⟩
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact ha ▸ a₂.2
          · exact ha ▸ b₂.2
        have hb₁_iv : b₁.1 ∈ V₁ ∩ V₂ := by
          refine ⟨b₁.2, ?_⟩
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨_, hb⟩ | ⟨_, hb⟩
          · exact hb ▸ b₂.2
          · exact hb ▸ a₂.2
        rw [hIV] at ha₁_iv hb₁_iv
        rw [← heq₁, Finset.mem_singleton]
        change s(a₁.1, b₁.1) = s(u, v)
        rcases ha₁_iv with ha | ha <;> rcases hb₁_iv with hb | hb
        · exact (hadj₁.ne (ha.trans hb.symm)).elim
        · rw [ha, hb]
        · rw [ha, hb, Sym2.eq_swap]
        · exact (hadj₁.ne (ha.trans hb.symm)).elim
      have hedges_sum :
          (H.induce V₁).edgeFinset.card + (H.induce V₂).edgeFinset.card ≤
            H.edgeFinset.card + 1 := by
        rw [← hE₁_card, ← hE₂_card, ← Finset.card_union_add_card_inter]
        have h1 : (E₁ ∪ E₂).card ≤ H.edgeFinset.card := Finset.card_le_card hE_union
        have h2 : (E₁ ∩ E₂).card ≤ 1 :=
          (Finset.card_le_card hE_inter).trans (by simp)
        omega
      have hex_side : ∃ Vi : Set W, (Vi = V₁ ∨ Vi = V₂) ∧ Fintype.card Vi < n ∧
          u ∈ Vi ∧ (H.induce Vi).edgeFinset.card < 2 * Fintype.card Vi - 3 := by
        by_cases hlt1 : (H.induce V₁).edgeFinset.card < 2 * Fintype.card V₁ - 3
        · exact ⟨V₁, Or.inl rfl, hV₁_lt, hu1, hlt1⟩
        · refine ⟨V₂, Or.inr rfl, hV₂_lt, hu2, ?_⟩
          omega
      obtain ⟨Vi, hVi_or, hVi_lt, huVi, hVi_edges⟩ := hex_side
      by_cases hrVi : r ∈ Vi
      · rcases ih (Fintype.card Vi) hVi_lt (H.induce Vi) rfl hVi_edges ⟨r, hrVi⟩ with
          hsep_r' | ⟨Y, hYsep, hYind, hr'Y⟩
        · have hl := hlift Vi hVi_or hsep_r' (Set.subsingleton_singleton.pairwise _)
          have himg : Subtype.val '' ({(⟨r, hrVi⟩ : Vi)} : Set Vi) = {r} := Set.image_singleton
          exact hno_cut_vert r (himg ▸ hl.1)
        · have hl := hlift Vi hVi_or hYsep hYind
          have hr_not_img : r ∉ Subtype.val '' Y := fun ⟨y, hy, hyr⟩ ↦
            hr'Y ((Subtype.ext hyr : y = ⟨r, hrVi⟩) ▸ hy)
          exact hnot_avoid (Subtype.val '' Y) hl.1 hl.2 hr_not_img
      · rcases ih (Fintype.card Vi) hVi_lt (H.induce Vi) rfl hVi_edges ⟨u, huVi⟩ with
          hsep_u' | ⟨Y, hYsep, hYind, _⟩
        · have hl := hlift Vi hVi_or hsep_u' (Set.subsingleton_singleton.pairwise _)
          have himg : Subtype.val '' ({(⟨u, huVi⟩ : Vi)} : Set Vi) = {u} := Set.image_singleton
          exact hno_cut_vert u (himg ▸ hl.1)
        · have hl := hlift Vi hVi_or hYsep hYind
          have hr_not_img : r ∉ Subtype.val '' Y := fun ⟨y, _, hyr⟩ ↦ hrVi (hyr ▸ y.2)
          exact hnot_avoid (Subtype.val '' Y) hl.1 hl.2 hr_not_img
    -- Step 5: Inspect `H.neighborSet r`.
    by_cases hNr_ind : H.IsIndepSet (H.neighborSet r)
    · by_cases hex_w : ∃ w ∉ H.neighborSet r, w ≠ r
      · exact hnot_avoid (H.neighborSet r)
          (isSeparator_neighborSet Set.Subset.rfl H.notMem_neighborSet_self hex_w)
          hNr_ind H.notMem_neighborSet_self
      · apply hnot_sep_r
        have hall_nb : ∀ w : W, w ≠ r → w ∈ H.neighborSet r := by
          intro w hwr
          by_contra hw_not
          exact hex_w ⟨w, hw_not, hwr⟩
        have hcard_compl : 1 < (({r} : Finset W)ᶜ).card := by
          rw [Finset.card_compl, Finset.card_singleton, hcard]
          omega
        obtain ⟨a, ha, b, hb, hab_ne⟩ := Finset.one_lt_card.mp hcard_compl
        have har : a ≠ r := by simpa using ha
        have hbr : b ≠ r := by simpa using hb
        rw [isSeparator_iff_exists_not_reachable]
        refine ⟨⟨a, har⟩, ⟨b, hbr⟩, ?_⟩
        rintro ⟨p⟩
        cases p with
        | nil => exact hab_ne rfl
        | @cons _ z _ hadj _ =>
          have hadj_val : H.Adj a z.1 := hadj
          exact hNr_ind (hall_nb a har) (hall_nb z.1 z.2) hadj_val.ne hadj_val
    · have hex_vw : ∃ v ∈ H.neighborSet r, ∃ w ∈ H.neighborSet r, H.Adj v w := by
        by_contra! hall
        exact hNr_ind fun v hv w hw _ ↦ hall v hv w hw
      obtain ⟨v, hrv, w, hrw, hvw⟩ := hex_vw
      have hcard' : Fintype.card ({v}ᶜ : Set W) = n - 1 := by
        rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton,
          Finset.card_compl, Finset.card_singleton, hcard]
      have hedges_H' : (contractEdgeInto H r v).edgeFinset.card < 2 * (n - 1) - 3 := by
        have hle := card_edgeFinset_contractEdgeInto_add_two_le hrv hrw hvw
        omega
      let r' : ({v}ᶜ : Set W) := ⟨r, hrv.ne⟩
      have hlifts := contractEdgeInto_lifts (H := H) hrv
      rcases ih (n - 1) (by omega) (contractEdgeInto H r v) hcard' hedges_H' r' with
        hsep_r' | ⟨Y, hYsep, hYind, hr'Y⟩
      · exact hno_two_clique_sep r v hrv (hlifts.1 hsep_r')
      · obtain ⟨hsepX, hindX, hrX⟩ := hlifts.2 hYsep hYind hr'Y
        exact hnot_avoid (Subtype.val '' Y) hsepX hindX hrX

/-- **Chen–Yu Theorem (2002)**: every finite simple graph `G` on `n` vertices with fewer than
`2n - 3` edges admits a **stable cut** (an independent vertex separator). -/
theorem exists_isIndepSet_separator_of_card_edgeFinset_lt.{u} {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hedges : G.edgeFinset.card < 2 * Fintype.card V - 3) :
    ∃ X : Set V, IsSeparator G X ∧ G.IsIndepSet X := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r⟩ := hne
  rcases isSeparator_singleton_or_exists_isIndepSet_separator_notMem hedges r with
    hsep_r | ⟨X, hsepX, hindX, _⟩
  · exact ⟨{r}, hsep_r, Set.subsingleton_singleton.pairwise _⟩
  · exact ⟨X, hsepX, hindX⟩

/-- Chromatic-cut formulation of **Chen–Yu's Stable Cut Theorem (2002)**: every finite simple graph
`G` on `n` vertices with fewer than `2n - 3` edges satisfies `G.HasSmallChromaticCut 2`. -/
theorem hasSmallChromaticCut_two_of_card_edgeFinset_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hedges : G.edgeFinset.card < 2 * Fintype.card V - 3) :
    G.HasSmallChromaticCut 2 :=
  hasSmallChromaticCut_two_iff.mpr (exists_isIndepSet_separator_of_card_edgeFinset_lt hedges)

/-- Exact edge count for Chen–Yu's extremal witness (`k = 2`): for `2 ≤ n`,
`cliqueJoinIndep 2 (n - 2)` has `n` vertices and `2 * n - 3` edges. -/
theorem card_edgeFinset_cliqueJoinIndep_two {n : ℕ} (hn : 2 ≤ n) :
    (cliqueJoinIndep 2 (n - 2)).edgeFinset.card = 2 * n - 3 := by
  rw [card_edgeFinset_cliqueJoinIndep]
  have hc : Nat.choose 2 2 = 1 := rfl
  rw [hc]
  omega

/-- Sharpness of **Chen–Yu's Stable Cut Theorem**: `cliqueJoinIndep 2 (n - 2)` has `2 * n - 3`
edges (for `2 ≤ n`) and admits no cut of chromatic number less than `2` (no stable cut). -/
theorem not_hasSmallChromaticCut_two_cliqueJoinIndep (m : ℕ) :
    ¬ (cliqueJoinIndep 2 m).HasSmallChromaticCut 2 :=
  not_hasSmallChromaticCut_cliqueJoinIndep 2 m

end ChenYu

end SimpleGraph

