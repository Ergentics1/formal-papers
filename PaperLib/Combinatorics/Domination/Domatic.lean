module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Coalition
public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Tactic.FinCases

/-!
# Domatic Partitions, Total Domatic Partitions, and Domatic Numbers

Foundational theory of finite-graph domatic partitions (`SimpleGraph.IsDomaticPartition`), the
domatic number $d(G)$ (`SimpleGraph.domaticNumber`), total domatic partitions
(`SimpleGraph.IsTotalDomaticPartition`), and the total domatic number $d_t(G)$
(`SimpleGraph.totalDomaticNumber`) on canonical `Mathlib` `SimpleGraph` carriers using
`Finpartition (Finset.univ : Finset V)`.

Includes spanning-subgraph monotonicity, graph-isomorphism invariance, degree and minimum-degree
upper bounds ($d(G) \le \delta(G) + 1$, $d_t(G) \le \delta(G)$, $2 d_t(G) \le |V|$, and
$d_t(G) \le d(G)$), exact evaluations on complete graphs ($d(K_V) = |V|$, $d_t(K_V) = \lfloor |V|
/ 2 \rfloor$) and edgeless graphs ($d(\overline{K_V}) = 1$ for nonempty $V$,
$d_t(\overline{K_V}) = 0$), and concrete non-vacuity and sharpness witnesses on $K_3$, $K_4$, and
$C_4$.

## Main declarations

- **Domatic partitions**: `SimpleGraph.IsDomaticPartition`, `SimpleGraph.isDomaticPartition_def`,
  `SimpleGraph.isDomaticPartition_iff`, `SimpleGraph.IsDomaticPartition.mono_graph`,
  `SimpleGraph.Iso.isDomaticPartition_map_iff`, `SimpleGraph.isDomaticPartition_top`,
  `SimpleGraph.isDomaticPartition_bot_top_graph`,
  `SimpleGraph.IsDomaticPartition.card_le_degree_add_one`,
  `SimpleGraph.IsDomaticPartition.card_le_card`.
- **Domatic number**: `SimpleGraph.domaticNumber`, `SimpleGraph.domaticNumber_def`,
  `SimpleGraph.bddAbove_domaticPartition_card`,
  `SimpleGraph.exists_isDomaticPartition_card_eq_domaticNumber`,
  `SimpleGraph.card_le_domaticNumber_of_isDomaticPartition`, `SimpleGraph.domaticNumber_le_card`,
  `SimpleGraph.one_le_domaticNumber_of_nonempty`, `SimpleGraph.domaticNumber_of_isEmpty`,
  `SimpleGraph.domaticNumber_eq_zero_iff`, `SimpleGraph.domaticNumber_mono`,
  `SimpleGraph.domaticNumber_le_degree_add_one`, `SimpleGraph.domaticNumber_le_minDegree_add_one`,
  `SimpleGraph.Iso.domaticNumber_eq`, `SimpleGraph.domaticNumber_top`,
  `SimpleGraph.domaticNumber_bot`.
- **Total domatic partitions**: `SimpleGraph.IsTotalDomaticPartition`,
  `SimpleGraph.isTotalDomaticPartition_def`, `SimpleGraph.isTotalDomaticPartition_iff`,
  `SimpleGraph.IsTotalDomaticPartition.isDomaticPartition`,
  `SimpleGraph.IsTotalDomaticPartition.mono_graph`,
  `SimpleGraph.Iso.isTotalDomaticPartition_map_iff`,
  `SimpleGraph.IsTotalDomaticPartition.two_le_card_part`,
  `SimpleGraph.IsTotalDomaticPartition.two_mul_card_le_card`,
  `SimpleGraph.IsTotalDomaticPartition.card_le_degree`,
  `SimpleGraph.isTotalDomaticPartition_top_iff`,
  `SimpleGraph.exists_isTotalDomaticPartition_top_of_hasNoIsolatedVertices`,
  `SimpleGraph.exists_isTotalDomaticPartition_iff`.
- **Total domatic number**: `SimpleGraph.totalDomaticNumber`,
  `SimpleGraph.totalDomaticNumber_def`, `SimpleGraph.bddAbove_totalDomaticPartition_card`,
  `SimpleGraph.exists_isTotalDomaticPartition_card_eq_totalDomaticNumber`,
  `SimpleGraph.card_le_totalDomaticNumber_of_isTotalDomaticPartition`,
  `SimpleGraph.two_mul_totalDomaticNumber_le_card`,
  `SimpleGraph.totalDomaticNumber_le_domaticNumber`, `SimpleGraph.totalDomaticNumber_le_degree`,
  `SimpleGraph.totalDomaticNumber_le_minDegree`, `SimpleGraph.totalDomaticNumber_of_isEmpty`,
  `SimpleGraph.one_le_totalDomaticNumber_iff`, `SimpleGraph.totalDomaticNumber_eq_zero_iff`,
  `SimpleGraph.totalDomaticNumber_mono`, `SimpleGraph.Iso.totalDomaticNumber_eq`,
  `SimpleGraph.totalDomaticNumber_top`, `SimpleGraph.totalDomaticNumber_bot`.
- **Witnesses and separations**: `SimpleGraph.domaticNumber_top_fin_three`,
  `SimpleGraph.totalDomaticNumber_top_fin_three`, `SimpleGraph.totalDomaticNumber_top_fin_four`,
  `SimpleGraph.totalDomaticNumber_lt_domaticNumber_top_fin_three`,
  `SimpleGraph.totalDomaticNumber_top_fin_three_lt_minDegree`,
  `SimpleGraph.domaticNumber_cycleGraph_four`, `SimpleGraph.totalDomaticNumber_cycleGraph_four`,
  `SimpleGraph.domaticNumber_cycleGraph_four_lt_minDegree_add_one`,
  `SimpleGraph.not_isDomaticPartition_bot_cycleGraph_four`,
  `SimpleGraph.exists_isDomaticPartition_not_isTotalDomaticPartition_cycleGraph_four`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Domatic Partitions and Domatic Number -/

section Domatic

variable {V W : Type*}

private lemma parts_top_eq_singleton_of_nonempty [Fintype V] [DecidableEq V] [Nonempty V] :
    (⊤ : Finpartition (Finset.univ : Finset V)).parts = {Finset.univ} := by
  have hne : (⊤ : Finpartition (Finset.univ : Finset V)).parts.Nonempty :=
    Finpartition.parts_nonempty _ Finset.univ_nonempty.ne_empty
  obtain ⟨A, hA⟩ := hne
  have hAu : A = Finset.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hA)
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hAu ▸ hA, fun B hB ↦
    Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hB)⟩

private lemma card_parts_top_of_nonempty [Fintype V] [DecidableEq V] [Nonempty V] :
    (⊤ : Finpartition (Finset.univ : Finset V)).parts.card = 1 := by
  rw [parts_top_eq_singleton_of_nonempty, Finset.card_singleton]

/-- A finite vertex partition `π` of `G` is a **domatic partition** if every part of `π` is a
dominating set of `G`. -/
def IsDomaticPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ A ∈ π.parts, G.IsDominatingSet (A : Set V)

/-- Definitional expansion of `SimpleGraph.IsDomaticPartition`. -/
lemma isDomaticPartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.IsDomaticPartition π = (∀ A ∈ π.parts, G.IsDominatingSet (A : Set V)) := (rfl)

@[simp, grind =]
lemma isDomaticPartition_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.IsDomaticPartition π ↔ ∀ A ∈ π.parts, G.IsDominatingSet (A : Set V) := Iff.rfl

/-- Domaticity of a vertex partition is monotone under adding edges (`G ≤ H`). -/
lemma IsDomaticPartition.mono_graph [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsDomaticPartition π) (hGH : G ≤ H) :
    H.IsDomaticPartition π := by
  rw [isDomaticPartition_iff]
  exact fun A hA ↦ ((isDomaticPartition_iff G π).mp hπ A hA).of_le hGH

private lemma isDomaticPartition_map_imp [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsDomaticPartition π) :
    H.IsDomaticPartition (e.mapFinpartition π) := by
  rw [isDomaticPartition_iff]
  intro B hB
  obtain ⟨A, hA, rfl⟩ := (e.mem_parts_mapFinpartition_iff π B).mp hB
  simpa [Finset.coe_map] using
    (e.isDominatingSet_image_iff (A : Set V)).mpr ((isDomaticPartition_iff G π).mp hπ A hA)

lemma Iso.isDomaticPartition_map_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    H.IsDomaticPartition (e.mapFinpartition π) ↔ G.IsDomaticPartition π :=
  ⟨fun h ↦ by simpa [e.symm_mapFinpartition] using isDomaticPartition_map_imp e.symm h,
    isDomaticPartition_map_imp e⟩

/-- The indiscrete vertex partition `⊤` is always domatic. -/
lemma isDomaticPartition_top [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.IsDomaticPartition (⊤ : Finpartition (Finset.univ : Finset V)) := by
  rw [isDomaticPartition_iff]
  intro A hA
  have hAu : A = Finset.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hA)
  simp [hAu]

/-- The discrete singleton partition `⊥` is domatic in the complete graph `⊤`. -/
lemma isDomaticPartition_bot_top_graph [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).IsDomaticPartition (⊥ : Finpartition (Finset.univ : Finset V)) := by
  rw [isDomaticPartition_iff]
  intro A hA
  obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
  rw [isDominatingSet_iff]
  intro w
  by_cases hw : w = u
  · exact Or.inl (by simp [hw])
  · exact Or.inr ⟨u, Finset.mem_coe.mpr (Finset.mem_singleton_self u), by simpa using hw⟩

/-- Every domatic partition has at most `G.degree v + 1` parts for any vertex `v`, because each
part meets the closed neighborhood of `v`. -/
theorem IsDomaticPartition.card_le_degree_add_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsDomaticPartition π) (v : V) : π.parts.card ≤ G.degree v + 1 := by
  have hsub : π.parts ⊆ (G.closedNeighborFinset v).image π.part := by
    intro A hA
    have hdom : G.IsDominatingSet (A : Set V) := (isDomaticPartition_iff G π).mp hπ A hA
    rcases isDominatingSet_iff.mp hdom v with hv | ⟨u, huA, hadj⟩
    · exact Finset.mem_image.mpr
        ⟨v, G.self_mem_closedNeighborFinset v, π.part_eq_of_mem hA (Finset.mem_coe.mp hv)⟩
    · refine Finset.mem_image.mpr ⟨u, (G.mem_closedNeighborFinset v u).mpr (Or.inr hadj), ?_⟩
      exact π.part_eq_of_mem hA (Finset.mem_coe.mp huA)
  calc
    π.parts.card ≤ ((G.closedNeighborFinset v).image π.part).card := Finset.card_le_card hsub
    _ ≤ (G.closedNeighborFinset v).card := Finset.card_image_le
    _ = G.degree v + 1 := by
      rw [G.closedNeighborFinset_def v,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
        G.card_neighborFinset_eq_degree v]

/-- Any domatic partition has at most `Fintype.card V` parts. -/
lemma IsDomaticPartition.card_le_card [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)} (_hπ : G.IsDomaticPartition π) :
    π.parts.card ≤ Fintype.card V :=
  π.card_parts_le_card.trans_eq Finset.card_univ

/-- The **domatic number** $d(G)$ of a finite graph `G`: the maximum cardinality of a domatic
partition of `G`. -/
noncomputable def domaticNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sSup {k : ℕ | ∃ π : Finpartition (Finset.univ : Finset V),
    G.IsDomaticPartition π ∧ π.parts.card = k}

/-- Definitional expansion of `SimpleGraph.domaticNumber`. -/
lemma domaticNumber_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.domaticNumber =
      sSup {k : ℕ | ∃ π : Finpartition (Finset.univ : Finset V),
        G.IsDomaticPartition π ∧ π.parts.card = k} := by
  let f : DecidableEq V → ℕ := fun inst ↦
    @sSup ℕ _ {k : ℕ | ∃ π : @Finpartition (Finset V) (@Finset.instLattice V inst) _ Finset.univ,
      @IsDomaticPartition V _ inst G π ∧ π.parts.card = k}
  exact congrArg f (Subsingleton.elim _ ‹DecidableEq V›)

/-- The set of cardinalities of domatic partitions of a finite graph is bounded above. -/
lemma bddAbove_domaticPartition_card [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsDomaticPartition π ∧ π.parts.card = k} :=
  ⟨Fintype.card V, fun _ ⟨_, hπ, hk⟩ ↦ hk ▸ hπ.card_le_card⟩

/-- Every finite graph admits a domatic partition whose number of parts equals
`G.domaticNumber`. -/
theorem exists_isDomaticPartition_card_eq_domaticNumber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsDomaticPartition π ∧ π.parts.card = G.domaticNumber := by
  rw [domaticNumber_def]
  exact Nat.sSup_mem
    (s := {k : ℕ | ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsDomaticPartition π ∧ π.parts.card = k})
    ⟨(⊤ : Finpartition (Finset.univ : Finset V)).parts.card, ⊤, G.isDomaticPartition_top, rfl⟩
    (bddAbove_domaticPartition_card G)

/-- The number of parts of any domatic partition of `G` is at most `G.domaticNumber`. -/
lemma card_le_domaticNumber_of_isDomaticPartition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsDomaticPartition π) :
    π.parts.card ≤ G.domaticNumber := by
  rw [domaticNumber_def]
  exact le_csSup (bddAbove_domaticPartition_card G) ⟨π, hπ, rfl⟩

/-- The domatic number never exceeds the number of vertices. -/
lemma domaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.domaticNumber ≤ Fintype.card V := by
  classical
  obtain ⟨π, hπ, hcard⟩ := G.exists_isDomaticPartition_card_eq_domaticNumber
  exact hcard ▸ hπ.card_le_card

/-- Every nonempty finite graph has domatic number at least `1`. -/
lemma one_le_domaticNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.domaticNumber := by
  classical
  simpa [card_parts_top_of_nonempty] using
    card_le_domaticNumber_of_isDomaticPartition G.isDomaticPartition_top

@[simp]
lemma domaticNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.domaticNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.domaticNumber_le_card.trans_eq Fintype.card_eq_zero)

@[grind =]
lemma domaticNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.domaticNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := G.one_le_domaticNumber_of_nonempty; omega,
    fun _ ↦ G.domaticNumber_of_isEmpty⟩

/-- Spanning-subgraph monotonicity: if `G ≤ H`, then `G.domaticNumber ≤ H.domaticNumber`. -/
@[gcongr]
lemma domaticNumber_mono [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.domaticNumber ≤ H.domaticNumber := by
  classical
  obtain ⟨π, hπ, hcard⟩ := G.exists_isDomaticPartition_card_eq_domaticNumber
  exact hcard ▸ card_le_domaticNumber_of_isDomaticPartition (hπ.mono_graph hGH)

/-- Vertex-degree upper bound: `G.domaticNumber ≤ G.degree v + 1` for every vertex `v`. -/
theorem domaticNumber_le_degree_add_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.domaticNumber ≤ G.degree v + 1 := by
  classical
  obtain ⟨π, hπ, hcard⟩ := G.exists_isDomaticPartition_card_eq_domaticNumber
  exact hcard ▸ hπ.card_le_degree_add_one v

/-- Minimum-degree upper bound: $d(G) \le \delta(G) + 1$. -/
theorem domaticNumber_le_minDegree_add_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.domaticNumber ≤ G.minDegree + 1 := by
  by_cases hV : Nonempty V
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact G.domaticNumber_le_degree_add_one v
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp

/-- Graph isomorphism preserves the domatic number. -/
lemma Iso.domaticNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.domaticNumber = H.domaticNumber := by
  classical
  rw [domaticNumber_def, domaticNumber_def]
  congr 1; ext k
  refine ⟨fun ⟨π, hπ, hk⟩ ↦ ?_, fun ⟨σ, hσ, hk⟩ ↦ ?_⟩
  · exact ⟨e.mapFinpartition π, (e.isDomaticPartition_map_iff π).mpr hπ, by simp [hk]⟩
  · exact ⟨e.symm.mapFinpartition σ, (e.symm.isDomaticPartition_map_iff σ).mpr hσ, by simp [hk]⟩

/-- The domatic number of the complete graph $K_V$ equals $|V|$. -/
@[simp]
lemma domaticNumber_top [Fintype V] : (⊤ : SimpleGraph V).domaticNumber = Fintype.card V := by
  classical
  refine le_antisymm (⊤ : SimpleGraph V).domaticNumber_le_card ?_
  simpa [Finpartition.card_bot] using
    card_le_domaticNumber_of_isDomaticPartition (isDomaticPartition_bot_top_graph (V := V))

/-- The domatic number of any nonempty edgeless graph $\overline{K_V}$ equals `1`. -/
@[simp]
lemma domaticNumber_bot [Fintype V] [Nonempty V] : (⊥ : SimpleGraph V).domaticNumber = 1 := by
  refine le_antisymm ?_ (⊥ : SimpleGraph V).one_le_domaticNumber_of_nonempty
  have hle := (⊥ : SimpleGraph V).domaticNumber_le_degree_add_one (Classical.arbitrary V)
  simpa using hle

end Domatic

/-! ### 2. Total Domatic Partitions and Total Domatic Number -/

section TotalDomatic

variable {V W : Type*}

/-- A finite vertex partition `π` of `G` is a **total domatic partition** if every part of `π`
is a total dominating set of `G`. -/
def IsTotalDomaticPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ A ∈ π.parts, IsTotalDominatingSet G (A : Set V)

/-- Definitional expansion of `SimpleGraph.IsTotalDomaticPartition`. -/
lemma isTotalDomaticPartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.IsTotalDomaticPartition π = (∀ A ∈ π.parts, IsTotalDominatingSet G (A : Set V)) := (rfl)

@[simp, grind =]
lemma isTotalDomaticPartition_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.IsTotalDomaticPartition π ↔ ∀ A ∈ π.parts, IsTotalDominatingSet G (A : Set V) := Iff.rfl

/-- Every total domatic partition is a domatic partition. -/
lemma IsTotalDomaticPartition.isDomaticPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsTotalDomaticPartition π) : G.IsDomaticPartition π := by
  rw [isDomaticPartition_iff]
  exact fun A hA ↦ ((isTotalDomaticPartition_iff G π).mp hπ A hA).isDominatingSet

/-- Total domaticity of a vertex partition is monotone under adding edges (`G ≤ H`). -/
lemma IsTotalDomaticPartition.mono_graph [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsTotalDomaticPartition π)
    (hGH : G ≤ H) : H.IsTotalDomaticPartition π := by
  rw [isTotalDomaticPartition_iff]
  exact fun A hA ↦ ((isTotalDomaticPartition_iff G π).mp hπ A hA).of_le hGH

private lemma isTotalDomaticPartition_map_imp [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsTotalDomaticPartition π) :
    H.IsTotalDomaticPartition (e.mapFinpartition π) := by
  rw [isTotalDomaticPartition_iff]
  intro B hB
  obtain ⟨A, hA, rfl⟩ := (e.mem_parts_mapFinpartition_iff π B).mp hB
  simpa [Finset.coe_map] using
    (PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e (A : Set V)).mpr
      ((isTotalDomaticPartition_iff G π).mp hπ A hA)

lemma Iso.isTotalDomaticPartition_map_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    H.IsTotalDomaticPartition (e.mapFinpartition π) ↔ G.IsTotalDomaticPartition π :=
  ⟨fun h ↦ by simpa [e.symm_mapFinpartition] using isTotalDomaticPartition_map_imp e.symm h,
    isTotalDomaticPartition_map_imp e⟩

/-- Every part of a total domatic partition has cardinality at least `2`. -/
theorem IsTotalDomaticPartition.two_le_card_part [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsTotalDomaticPartition π) {A : Finset V} (hA : A ∈ π.parts) : 2 ≤ A.card := by
  obtain ⟨v, hv⟩ := π.nonempty_of_mem_parts hA
  obtain ⟨u, hu, hadj⟩ := (isTotalDomaticPartition_iff G π).mp hπ A hA v
  exact Finset.one_lt_card.mpr ⟨v, hv, u, Finset.mem_coe.mp hu, G.ne_of_adj hadj⟩

/-- Twice the number of parts of a total domatic partition is at most `Fintype.card V`. -/
theorem IsTotalDomaticPartition.two_mul_card_le_card [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsTotalDomaticPartition π) : 2 * π.parts.card ≤ Fintype.card V := by
  calc
    2 * π.parts.card = ∑ _ ∈ π.parts, 2 := by simp [mul_comm]
    _ ≤ ∑ A ∈ π.parts, A.card := Finset.sum_le_sum fun A hA ↦ hπ.two_le_card_part hA
    _ = (Finset.univ : Finset V).card := π.sum_card_parts
    _ = Fintype.card V := Finset.card_univ

/-- Every total domatic partition has at most `G.degree v` parts for any vertex `v`, because each
part meets the open neighborhood of `v`. -/
theorem IsTotalDomaticPartition.card_le_degree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsTotalDomaticPartition π) (v : V) : π.parts.card ≤ G.degree v := by
  have hsub : π.parts ⊆ (G.neighborFinset v).image π.part := by
    intro A hA
    obtain ⟨u, huA, hadj⟩ := (isTotalDomaticPartition_iff G π).mp hπ A hA v
    refine Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj, ?_⟩
    exact π.part_eq_of_mem hA (Finset.mem_coe.mp huA)
  calc
    π.parts.card ≤ ((G.neighborFinset v).image π.part).card := Finset.card_le_card hsub
    _ ≤ (G.neighborFinset v).card := Finset.card_image_le
    _ = G.degree v := G.card_neighborFinset_eq_degree v

/-- The indiscrete partition `⊤` is total domatic iff `G` has no isolated vertices. -/
lemma isTotalDomaticPartition_top_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.IsTotalDomaticPartition (⊤ : Finpartition (Finset.univ : Finset V)) ↔
      G.HasNoIsolatedVertices := by
  refine ⟨fun h v ↦ ?_, fun hG ↦ ?_⟩
  · obtain ⟨A, hA, _⟩ :=
      (⊤ : Finpartition (Finset.univ : Finset V)).exists_mem (Finset.mem_univ v)
    exact ((isTotalDomaticPartition_iff G ⊤).mp h A hA).hasNoIsolatedVertices v
  · rw [isTotalDomaticPartition_iff]
    intro A hA
    have hAu : A = Finset.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hA)
    rw [hAu, Finset.coe_univ]
    exact (isTotalDominatingSet_univ_iff G).mpr hG

/-- If `G` has no isolated vertices, the indiscrete partition `⊤` is total domatic. -/
lemma exists_isTotalDomaticPartition_top_of_hasNoIsolatedVertices [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.IsTotalDomaticPartition (⊤ : Finpartition (Finset.univ : Finset V)) :=
  (isTotalDomaticPartition_top_iff G).mpr hG

/-- A finite graph admits a total domatic partition iff it has no isolated vertices. -/
lemma exists_isTotalDomaticPartition_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (∃ π : Finpartition (Finset.univ : Finset V), G.IsTotalDomaticPartition π) ↔
      G.HasNoIsolatedVertices := by
  refine ⟨fun ⟨π, hπ⟩ v ↦ ?_, fun hG ↦ ⟨⊤, (isTotalDomaticPartition_top_iff G).mpr hG⟩⟩
  obtain ⟨A, hA, _⟩ := π.exists_mem (Finset.mem_univ v)
  exact ((isTotalDomaticPartition_iff G π).mp hπ A hA).hasNoIsolatedVertices v

/-- The **total domatic number** $d_t(G)$ of a finite graph `G`: the maximum cardinality of a
total domatic partition of `G` (defaulting to `0` when `G` has an isolated vertex or `V` is
empty). -/
noncomputable def totalDomaticNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sSup {k : ℕ | ∃ π : Finpartition (Finset.univ : Finset V),
    G.IsTotalDomaticPartition π ∧ π.parts.card = k}

/-- Definitional expansion of `SimpleGraph.totalDomaticNumber`. -/
lemma totalDomaticNumber_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.totalDomaticNumber =
      sSup {k : ℕ | ∃ π : Finpartition (Finset.univ : Finset V),
        G.IsTotalDomaticPartition π ∧ π.parts.card = k} := by
  let f : DecidableEq V → ℕ := fun inst ↦
    @sSup ℕ _ {k : ℕ | ∃ π : @Finpartition (Finset V) (@Finset.instLattice V inst) _ Finset.univ,
      @IsTotalDomaticPartition V _ inst G π ∧ π.parts.card = k}
  exact congrArg f (Subsingleton.elim _ ‹DecidableEq V›)

/-- The set of cardinalities of total domatic partitions of a finite graph is bounded above. -/
lemma bddAbove_totalDomaticPartition_card [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsTotalDomaticPartition π ∧ π.parts.card = k} :=
  ⟨Fintype.card V, fun _ ⟨_, hπ, hk⟩ ↦ hk ▸ hπ.isDomaticPartition.card_le_card⟩

private lemma totalDomaticNumber_eq_zero_of_not_hasNoIsolatedVertices [Fintype V]
    {G : SimpleGraph V} (hG : ¬ G.HasNoIsolatedVertices) : G.totalDomaticNumber = 0 := by
  classical
  rw [totalDomaticNumber_def]
  have hem : {k : ℕ | ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsTotalDomaticPartition π ∧ π.parts.card = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro π hπ _
    exact hG ((exists_isTotalDomaticPartition_iff G).mp ⟨π, hπ⟩)
  rw [hem, csSup_empty, Nat.bot_eq_zero]

/-- Every finite graph without isolated vertices admits a total domatic partition whose number of
parts equals `G.totalDomaticNumber`. -/
theorem exists_isTotalDomaticPartition_card_eq_totalDomaticNumber [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsTotalDomaticPartition π ∧ π.parts.card = G.totalDomaticNumber := by
  rw [totalDomaticNumber_def]
  exact Nat.sSup_mem
    (s := {k : ℕ | ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsTotalDomaticPartition π ∧ π.parts.card = k})
    ⟨(⊤ : Finpartition (Finset.univ : Finset V)).parts.card, ⊤,
      exists_isTotalDomaticPartition_top_of_hasNoIsolatedVertices hG, rfl⟩
    (bddAbove_totalDomaticPartition_card G)

/-- The number of parts of any total domatic partition of `G` is at most
`G.totalDomaticNumber`. -/
lemma card_le_totalDomaticNumber_of_isTotalDomaticPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsTotalDomaticPartition π) : π.parts.card ≤ G.totalDomaticNumber := by
  rw [totalDomaticNumber_def]
  exact le_csSup (bddAbove_totalDomaticPartition_card G) ⟨π, hπ, rfl⟩

/-- Twice the total domatic number never exceeds the number of vertices: $2 d_t(G) \le |V|$. -/
theorem two_mul_totalDomaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    2 * G.totalDomaticNumber ≤ Fintype.card V := by
  classical
  by_cases hG : G.HasNoIsolatedVertices
  · obtain ⟨π, hπ, hcard⟩ := G.exists_isTotalDomaticPartition_card_eq_totalDomaticNumber hG
    exact hcard ▸ hπ.two_mul_card_le_card
  · simp [totalDomaticNumber_eq_zero_of_not_hasNoIsolatedVertices hG]

/-- The total domatic number never exceeds the domatic number: $d_t(G) \le d(G)$. -/
theorem totalDomaticNumber_le_domaticNumber [Fintype V] (G : SimpleGraph V) :
    G.totalDomaticNumber ≤ G.domaticNumber := by
  classical
  by_cases hG : G.HasNoIsolatedVertices
  · obtain ⟨π, hπ, hcard⟩ := G.exists_isTotalDomaticPartition_card_eq_totalDomaticNumber hG
    exact hcard ▸ card_le_domaticNumber_of_isDomaticPartition hπ.isDomaticPartition
  · simp [totalDomaticNumber_eq_zero_of_not_hasNoIsolatedVertices hG]

/-- Vertex-degree upper bound: `G.totalDomaticNumber ≤ G.degree v` for every vertex `v`. -/
theorem totalDomaticNumber_le_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.totalDomaticNumber ≤ G.degree v := by
  classical
  by_cases hG : G.HasNoIsolatedVertices
  · obtain ⟨π, hπ, hcard⟩ := G.exists_isTotalDomaticPartition_card_eq_totalDomaticNumber hG
    exact hcard ▸ hπ.card_le_degree v
  · simp [totalDomaticNumber_eq_zero_of_not_hasNoIsolatedVertices hG]

/-- Minimum-degree upper bound: $d_t(G) \le \delta(G)$. -/
theorem totalDomaticNumber_le_minDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.totalDomaticNumber ≤ G.minDegree := by
  by_cases hV : Nonempty V
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact G.totalDomaticNumber_le_degree v
  · have hzero : 2 * G.totalDomaticNumber ≤ 0 := by
      have : IsEmpty V := not_nonempty_iff.mp hV
      simpa [Fintype.card_eq_zero] using G.two_mul_totalDomaticNumber_le_card
    omega

@[simp]
lemma totalDomaticNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.totalDomaticNumber = 0 := by
  have h := G.two_mul_totalDomaticNumber_le_card
  rw [Fintype.card_eq_zero] at h
  omega

/-- A finite graph satisfies $1 \le d_t(G)$ iff it is nonempty and has no isolated vertices. -/
lemma one_le_totalDomaticNumber_iff [Fintype V] (G : SimpleGraph V) :
    1 ≤ G.totalDomaticNumber ↔ Nonempty V ∧ G.HasNoIsolatedVertices := by
  classical
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hV, hG⟩ ↦ ?_⟩
  · by_contra hne
    have : IsEmpty V := not_nonempty_iff.mp hne
    have hz := G.totalDomaticNumber_of_isEmpty
    omega
  · by_contra hG
    have hz := totalDomaticNumber_eq_zero_of_not_hasNoIsolatedVertices hG
    omega
  · simpa [card_parts_top_of_nonempty] using card_le_totalDomaticNumber_of_isTotalDomaticPartition
      (exists_isTotalDomaticPartition_top_of_hasNoIsolatedVertices hG)

@[grind =]
lemma totalDomaticNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.totalDomaticNumber = 0 ↔ IsEmpty V ∨ ¬ G.HasNoIsolatedVertices := by
  rw [← not_iff_not, not_or, not_not, ← not_nonempty_iff, not_not,
    ← G.one_le_totalDomaticNumber_iff]
  exact ⟨fun h ↦ Nat.pos_of_ne_zero h, fun h ↦ by omega⟩

/-- Spanning-subgraph monotonicity: if `G ≤ H`, then
`G.totalDomaticNumber ≤ H.totalDomaticNumber`. -/
@[gcongr]
lemma totalDomaticNumber_mono [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.totalDomaticNumber ≤ H.totalDomaticNumber := by
  classical
  by_cases hG : G.HasNoIsolatedVertices
  · obtain ⟨π, hπ, hcard⟩ := G.exists_isTotalDomaticPartition_card_eq_totalDomaticNumber hG
    exact hcard ▸ card_le_totalDomaticNumber_of_isTotalDomaticPartition (hπ.mono_graph hGH)
  · simp [totalDomaticNumber_eq_zero_of_not_hasNoIsolatedVertices hG]

/-- Graph isomorphism preserves the total domatic number. -/
lemma Iso.totalDomaticNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.totalDomaticNumber = H.totalDomaticNumber := by
  classical
  rw [totalDomaticNumber_def, totalDomaticNumber_def]
  congr 1; ext k
  refine ⟨fun ⟨π, hπ, hk⟩ ↦ ?_, fun ⟨σ, hσ, hk⟩ ↦ ?_⟩
  · exact ⟨e.mapFinpartition π, (e.isTotalDomaticPartition_map_iff π).mpr hπ, by simp [hk]⟩
  · exact ⟨e.symm.mapFinpartition σ, (e.symm.isTotalDomaticPartition_map_iff σ).mpr hσ,
      by simp [hk]⟩

private def topBucket (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin (n / 2) :=
  ⟨min (i.val / 2) (n / 2 - 1), by omega⟩

private def topBucketPart (n : ℕ) (hn : 2 ≤ n) (j : Fin (n / 2)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ topBucket n hn i = j

private lemma mem_topBucketPart_iff {n : ℕ} (hn : 2 ≤ n) (j : Fin (n / 2)) (i : Fin n) :
    i ∈ topBucketPart n hn j ↔ topBucket n hn i = j := by
  simp [topBucketPart]

private lemma two_mul_mem_topBucketPart {n : ℕ} (hn : 2 ≤ n) (j : Fin (n / 2)) :
    ⟨2 * j.val, by have := j.isLt; omega⟩ ∈ topBucketPart n hn j := by
  rw [mem_topBucketPart_iff]
  ext
  have := j.isLt
  simp [topBucket]
  omega

private lemma two_mul_add_one_mem_topBucketPart {n : ℕ} (hn : 2 ≤ n) (j : Fin (n / 2)) :
    ⟨2 * j.val + 1, by have := j.isLt; omega⟩ ∈ topBucketPart n hn j := by
  rw [mem_topBucketPart_iff]
  ext
  have := j.isLt
  simp [topBucket]
  omega

private lemma two_le_card_topBucketPart {n : ℕ} (hn : 2 ≤ n) (j : Fin (n / 2)) :
    2 ≤ (topBucketPart n hn j).card := by
  refine Finset.one_lt_card.mpr ⟨⟨2 * j.val, by have := j.isLt; omega⟩,
    two_mul_mem_topBucketPart hn j, ⟨2 * j.val + 1, by have := j.isLt; omega⟩,
    two_mul_add_one_mem_topBucketPart hn j, ?_⟩
  intro h
  have hv := congrArg Fin.val h
  dsimp only at hv
  omega

private lemma topBucketPart_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (topBucketPart n hn) := by
  intro j₁ j₂ h
  have hmem : ⟨2 * j₁.val, by have := j₁.isLt; omega⟩ ∈ topBucketPart n hn j₂ :=
    h ▸ two_mul_mem_topBucketPart hn j₁
  rw [mem_topBucketPart_iff] at hmem
  have hmem₁ := two_mul_mem_topBucketPart hn j₁
  rw [mem_topBucketPart_iff] at hmem₁
  exact hmem₁.symm.trans hmem

private def completeTopTotalDomaticPartition (n : ℕ) (hn : 2 ≤ n) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique (Finset.univ.image (topBucketPart n hn))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun i _ ↦ ⟨topBucketPart n hn (topBucket n hn i),
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (mem_topBucketPart_iff hn _ i).mpr rfl⟩,
      fun t ⟨ht, hit⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
        rw [(mem_topBucketPart_iff hn j i).mp hit]⟩)
    (fun h ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      have hcard := two_le_card_topBucketPart hn j
      rw [hj, Finset.card_empty] at hcard
      omega)

/-- The total domatic number of the complete graph $K_V$ equals $\lfloor |V| / 2 \rfloor$. -/
@[simp]
theorem totalDomaticNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).totalDomaticNumber = Fintype.card V / 2 := by
  refine le_antisymm ?_ ?_
  · have h := (⊤ : SimpleGraph V).two_mul_totalDomaticNumber_le_card
    omega
  · by_cases h2 : 2 ≤ Fintype.card V
    · let n := Fintype.card V
      have hiso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin n)) := by
        simpa [SimpleGraph.completeGraph_eq_top] using
          SimpleGraph.Iso.completeGraph (Fintype.equivFin V)
      rw [hiso.totalDomaticNumber_eq]
      let π := completeTopTotalDomaticPartition n h2
      have hπ : (⊤ : SimpleGraph (Fin n)).IsTotalDomaticPartition π := by
        rw [isTotalDomaticPartition_iff]
        intro A hA v
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
        have hlt : 1 < (topBucketPart n h2 j).card :=
          Nat.lt_of_lt_of_le Nat.one_lt_two (two_le_card_topBucketPart h2 j)
        obtain ⟨u, huA, huv⟩ := Finset.exists_mem_ne hlt v
        exact ⟨u, Finset.mem_coe.mpr huA, by simpa using huv.symm⟩
      have hcard : π.parts.card = n / 2 := by
        change (Finset.univ.image (topBucketPart n h2)).card = n / 2
        rw [Finset.card_image_of_injective _ (topBucketPart_injective h2), Finset.card_univ,
          Fintype.card_fin]
      exact hcard ▸ card_le_totalDomaticNumber_of_isTotalDomaticPartition hπ
    · have hdiv : Fintype.card V / 2 = 0 := by omega
      rw [hdiv]
      exact Nat.zero_le _

/-- The total domatic number of any edgeless graph $\overline{K_V}$ equals `0`. -/
@[simp]
lemma totalDomaticNumber_bot [Fintype V] : (⊥ : SimpleGraph V).totalDomaticNumber = 0 := by
  by_cases hV : Nonempty V
  · have hle := (⊥ : SimpleGraph V).totalDomaticNumber_le_degree (Classical.arbitrary V)
    simpa using hle
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact (⊥ : SimpleGraph V).totalDomaticNumber_of_isEmpty

end TotalDomatic

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def cycleFourOppositePartition : Finpartition (Finset.univ : Finset (Fin 4)) :=
  Finpartition.ofExistsUnique {({0, 2} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4))}
    (fun _ _ ↦ Finset.subset_univ _)
    (fun i _ ↦ by
      fin_cases i
      · refine ⟨{0, 2}, ⟨by simp, by simp⟩, fun t ⟨ht, hit⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rfl
        · rw [Finset.mem_singleton.mp ht'] at hit; simp at hit
      · refine ⟨{1, 3}, ⟨by simp, by simp⟩, fun t ⟨ht, hit⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · simp at hit
        · rw [Finset.mem_singleton.mp ht']
      · refine ⟨{0, 2}, ⟨by simp, by simp⟩, fun t ⟨ht, hit⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rfl
        · rw [Finset.mem_singleton.mp ht'] at hit; simp at hit
      · refine ⟨{1, 3}, ⟨by simp, by simp⟩, fun t ⟨ht, hit⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · simp at hit
        · rw [Finset.mem_singleton.mp ht'])
    (by decide)

private def cycleFourAdjPartition : Finpartition (Finset.univ : Finset (Fin 4)) :=
  Finpartition.ofExistsUnique {({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))}
    (fun _ _ ↦ Finset.subset_univ _)
    (fun i _ ↦ by
      fin_cases i
      · refine ⟨{0, 1}, ⟨by simp, by simp⟩, fun t ⟨ht, hit⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rfl
        · rw [Finset.mem_singleton.mp ht'] at hit; simp at hit
      · refine ⟨{0, 1}, ⟨by simp, by simp⟩, fun t ⟨ht, hit⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rfl
        · rw [Finset.mem_singleton.mp ht'] at hit; simp at hit
      · refine ⟨{2, 3}, ⟨by simp, by simp⟩, fun t ⟨ht, hit⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · simp at hit
        · rw [Finset.mem_singleton.mp ht']
      · refine ⟨{2, 3}, ⟨by simp, by simp⟩, fun t ⟨ht, hit⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · simp at hit
        · rw [Finset.mem_singleton.mp ht'])
    (by decide)

/-- Concrete evaluation: $d(K_3) = 3$. -/
theorem domaticNumber_top_fin_three : (⊤ : SimpleGraph (Fin 3)).domaticNumber = 3 := by simp

/-- Concrete evaluation: $d_t(K_3) = 1$. -/
theorem totalDomaticNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).totalDomaticNumber = 1 := by simp

/-- Concrete evaluation: $d_t(K_4) = 2$. -/
theorem totalDomaticNumber_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).totalDomaticNumber = 2 := by simp

/-- Strict separation on $K_3$: $d_t(K_3) = 1 < 3 = d(K_3)$. -/
theorem totalDomaticNumber_lt_domaticNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).totalDomaticNumber < (⊤ : SimpleGraph (Fin 3)).domaticNumber := by
  simp

/-- Strict separation on $K_3$: $d_t(K_3) = 1 < 2 = \delta(K_3)$. -/
theorem totalDomaticNumber_top_fin_three_lt_minDegree :
    (⊤ : SimpleGraph (Fin 3)).totalDomaticNumber < (⊤ : SimpleGraph (Fin 3)).minDegree := by
  have hmin : (⊤ : SimpleGraph (Fin 3)).minDegree = 2 := by decide
  rw [totalDomaticNumber_top_fin_three, hmin]
  decide

/-- Exact evaluation on the 4-cycle: $d(C_4) = 2$. -/
theorem domaticNumber_cycleGraph_four : (cycleGraph 4).domaticNumber = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨π, hπ, hcard⟩ :=
      (cycleGraph 4).exists_isDomaticPartition_card_eq_domaticNumber
    rw [← hcard]
    by_contra hlt
    have _hge : 3 ≤ π.parts.card := by omega
    have hex : ∃ A ∈ π.parts, A.card < 2 := by
      by_contra hall
      push Not at hall
      have hsum : 6 ≤ ∑ A ∈ π.parts, A.card := by
        calc
          6 ≤ 2 * π.parts.card := by omega
          _ = ∑ _ ∈ π.parts, 2 := by simp [mul_comm]
          _ ≤ ∑ A ∈ π.parts, A.card := Finset.sum_le_sum fun A hA ↦ hall A hA
      have htot : ∑ A ∈ π.parts, A.card = 4 := by
        simpa [Finset.card_univ, Fintype.card_fin] using π.sum_card_parts
      omega
    obtain ⟨A, hA, hAcard⟩ := hex
    have hne : A.Nonempty := π.nonempty_of_mem_parts hA
    have h1 : A.card = 1 := by
      have : 1 ≤ A.card := Finset.card_pos.mpr hne
      omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    have hdom := (isDomaticPartition_iff (cycleGraph 4) π).mp hπ {v} hA
    have hnot : ∀ u : Fin 4,
        ¬ (cycleGraph 4).IsDominatingSet (({u} : Finset (Fin 4)) : Set (Fin 4)) := by decide
    exact hnot v hdom
  · have hπ : (cycleGraph 4).IsDomaticPartition cycleFourOppositePartition := by
      rw [isDomaticPartition_iff]
      intro A hA
      change A ∈ ({({0, 2} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4))} :
        Finset (Finset (Fin 4))) at hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> decide
    have hcard : cycleFourOppositePartition.parts.card = 2 := by
      change ({({0, 2} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4))} :
        Finset (Finset (Fin 4))).card = 2
      decide
    exact hcard ▸ card_le_domaticNumber_of_isDomaticPartition hπ

/-- Exact evaluation on the 4-cycle: $d_t(C_4) = 2$. -/
theorem totalDomaticNumber_cycleGraph_four : (cycleGraph 4).totalDomaticNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have h := (cycleGraph 4).two_mul_totalDomaticNumber_le_card
    rw [Fintype.card_fin] at h
    omega
  · have hπ : (cycleGraph 4).IsTotalDomaticPartition cycleFourAdjPartition := by
      rw [isTotalDomaticPartition_iff]
      intro A hA
      change A ∈ ({({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))} :
        Finset (Finset (Fin 4))) at hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> decide
    have hcard : cycleFourAdjPartition.parts.card = 2 := by
      change ({({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))} :
        Finset (Finset (Fin 4))).card = 2
      decide
    exact hcard ▸ card_le_totalDomaticNumber_of_isTotalDomaticPartition hπ

/-- Sharpness witness on $C_4$: $d(C_4) = 2 < 3 = \delta(C_4) + 1$. -/
theorem domaticNumber_cycleGraph_four_lt_minDegree_add_one :
    (cycleGraph 4).domaticNumber < (cycleGraph 4).minDegree + 1 := by
  have hmin : (cycleGraph 4).minDegree = 2 := by decide
  rw [domaticNumber_cycleGraph_four, hmin]
  decide

/-- Negative witness for `IsDomaticPartition`: the singleton partition `⊥` of $C_4$ is not
domatic. -/
theorem not_isDomaticPartition_bot_cycleGraph_four :
    ¬ (cycleGraph 4).IsDomaticPartition (⊥ : Finpartition (Finset.univ : Finset (Fin 4))) := by
  intro hπ
  have hmem : ({0} : Finset (Fin 4)) ∈
      (⊥ : Finpartition (Finset.univ : Finset (Fin 4))).parts :=
    Finpartition.mem_bot_iff.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  have hdom := (isDomaticPartition_iff (cycleGraph 4) ⊥).mp hπ {0} hmem
  have hbad : ¬ (cycleGraph 4).IsDominatingSet (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    decide
  exact hbad hdom

/-- Separation witness on $C_4$: the opposite-pair partition `{{0, 2}, {1, 3}}` is domatic of
size `2` but not total domatic. -/
theorem exists_isDomaticPartition_not_isTotalDomaticPartition_cycleGraph_four :
    ∃ π : Finpartition (Finset.univ : Finset (Fin 4)),
      (cycleGraph 4).IsDomaticPartition π ∧ π.parts.card = 2 ∧
        ¬ (cycleGraph 4).IsTotalDomaticPartition π := by
  refine ⟨cycleFourOppositePartition, ?_, ?_, ?_⟩
  · rw [isDomaticPartition_iff]
    intro A hA
    change A ∈ ({({0, 2} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4))} :
      Finset (Finset (Fin 4))) at hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl <;> decide
  · change ({({0, 2} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4))} :
      Finset (Finset (Fin 4))).card = 2
    decide
  · intro htd
    have hmem : ({0, 2} : Finset (Fin 4)) ∈ cycleFourOppositePartition.parts := by
      change ({0, 2} : Finset (Fin 4)) ∈ ({({0, 2} : Finset (Fin 4)),
        ({1, 3} : Finset (Fin 4))} : Finset (Finset (Fin 4)))
      simp
    have hbad : ¬ IsTotalDominatingSet (cycleGraph 4)
        (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by decide
    exact hbad ((isTotalDomaticPartition_iff (cycleGraph 4) _).mp htd {0, 2} hmem)

end Witnesses

end SimpleGraph
