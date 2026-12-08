module

public import PaperLib.Combinatorics.Domination.Fractional
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Greedy Graph Domination, Ratio Bounds, and Clark–Shekhtman–Suen–Fisher Bounds

Reusable Layer-3 combinatorics for the greedy dominating-set algorithm on finite simple graphs
(`SimpleGraph`) with a vertex linear order (`LinearOrder`), its footprint partition, the
Johnson–Lovász–Schrijver logarithmic ratio bound against `SimpleGraph.fracDominationNumber`, and
the Clark–Shekhtman–Suen–Fisher (CSSF) minimum-degree bound with $\Theta(\ln \delta / \delta)$
asymptotics.

## Main declarations

- **Greedy sequence & number**: `SimpleGraph.greedyStep`, `SimpleGraph.greedyStep_max_gain`,
  `SimpleGraph.greedyStep_tie_break`, `SimpleGraph.one_le_card_sdiff_greedyStep`,
  `SimpleGraph.greedyStep_mem_of_forall_lt`, `SimpleGraph.card_sdiff_union_greedyStep_lt`,
  `SimpleGraph.greedyDominationListFrom`, `SimpleGraph.greedyDominationSeq`,
  `SimpleGraph.greedyDominationNumber`, `SimpleGraph.greedyDominationSeq_nodup`,
  `SimpleGraph.isDominatingSet_greedyDominationSeq`,
  `SimpleGraph.dominationNumber_le_greedyDominationNumber`, `SimpleGraph.greedyDominationSeq_bot`,
  `SimpleGraph.greedyDominationNumber_bot`, `SimpleGraph.greedyDominationNumber_top`,
  `SimpleGraph.Iso.greedyDominationNumber_eq`.
- **Trace, footprint & bounds**: `SimpleGraph.greedyDomBefore`, `SimpleGraph.greedyFootprint`,
  `SimpleGraph.one_le_card_greedyFootprint`, `SimpleGraph.disjoint_greedyFootprint`,
  `SimpleGraph.biUnion_greedyFootprint_eq_univ`, `SimpleGraph.sum_card_greedyFootprint_eq_card`,
  `SimpleGraph.card_sdiff_greedyDomBefore_le_card_greedyFootprint`,
  `SimpleGraph.card_greedyFootprint_antitone`,
  `SimpleGraph.greedyDominationNumber_le_one_add_log_mul_fracDominationNumber`,
  `SimpleGraph.greedyDominationNumber_div_fracDominationNumber_le`, `SimpleGraph.cssfFactor`,
  `SimpleGraph.cssfFactor_isTheta`, `SimpleGraph.greedyDominationNumber_le_cssfBound`.
- **Nontrivial witnesses**: `SimpleGraph.centerFirstFinFiveOrder`,
  `SimpleGraph.dominationNumber_pathGraph_five`,
  `SimpleGraph.greedyDominationNumber_pathGraph_five`,
  `SimpleGraph.greedyDominationNumber_pathGraph_five_centerFirst`,
  `SimpleGraph.dominationNumber_lt_greedyDominationNumber_pathGraph_five_centerFirst`,
  `SimpleGraph.greedyDominationNumber_top_fin_two`,
  `SimpleGraph.greedyDominationNumber_cycleGraph_five`,
  `SimpleGraph.domination_chain_and_bounds_cycleGraph_five`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Greedy Step, Dominating Sequence, and Greedy Domination Number -/

section GreedySeq

variable {V : Type*} [Fintype V] [LinearOrder V]

private lemma exists_notMem_of_ne_univ {U : Finset V} (hU : U ≠ Finset.univ) :
    ∃ w : V, w ∉ U := by
  by_contra h; push Not at h; exact hU (Finset.eq_univ_iff_forall.mpr h)

/-- Given a finite simple graph `G` on a linearly ordered vertex set `V` and a proper subset
`U ≠ Finset.univ` of already dominated vertices, `G.greedyStep U hU` selects the least vertex
`v` (with respect to `LinearOrder V`) maximizing `#(N_G[v] \ U)`. -/
noncomputable def greedyStep (G : SimpleGraph V) (U : Finset V) (hU : U ≠ Finset.univ) : V :=
  have hne : (Finset.univ : Finset V).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    exact hU (Finset.eq_univ_iff_forall.mpr fun w ↦
      False.elim (by simpa [hem] using Finset.mem_univ w))
  let s : Finset ℕ :=
    (Finset.univ : Finset V).image fun w ↦ (G.closedNeighborFinset w \ U).card
  let m : ℕ := s.max' (hne.image _)
  have hm : ((Finset.univ : Finset V).filter
      fun v ↦ (G.closedNeighborFinset v \ U).card = m).Nonempty := by
    obtain ⟨v, hv, hfv⟩ := Finset.mem_image.mp (Finset.max'_mem s (hne.image _))
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hfv⟩⟩
  ((Finset.univ : Finset V).filter
    fun v ↦ (G.closedNeighborFinset v \ U).card = m).min' hm

private lemma greedyStep_congr {G : SimpleGraph V} {U₁ U₂ : Finset V} (h : U₁ = U₂)
    (h₁ : U₁ ≠ Finset.univ) (h₂ : U₂ ≠ Finset.univ) :
    G.greedyStep U₁ h₁ = G.greedyStep U₂ h₂ := by subst h; rfl

private lemma greedyStep_mem_filter (G : SimpleGraph V) (U : Finset V) (hU : U ≠ Finset.univ) :
    (G.closedNeighborFinset (G.greedyStep U hU) \ U).card =
      ((Finset.univ : Finset V).image fun w ↦ (G.closedNeighborFinset w \ U).card).max'
        (Finset.Nonempty.image
          ⟨Classical.choose (exists_notMem_of_ne_univ hU), Finset.mem_univ _⟩ _) := by
  have himg : ((Finset.univ : Finset V).image
      fun w ↦ (G.closedNeighborFinset w \ U).card).Nonempty :=
    Finset.Nonempty.image ⟨Classical.choose (exists_notMem_of_ne_univ hU), Finset.mem_univ _⟩ _
  have hm : G.greedyStep U hU ∈ (Finset.univ : Finset V).filter (fun v ↦
      (G.closedNeighborFinset v \ U).card = ((Finset.univ : Finset V).image
        fun w ↦ (G.closedNeighborFinset w \ U).card).max' himg) := by
    unfold greedyStep; exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hm).2

/-- Every vertex `w` satisfies `#(N_G[w] \ U) ≤ #(N_G[greedyStep G U hU] \ U)`. -/
theorem greedyStep_max_gain (G : SimpleGraph V) (U : Finset V) (hU : U ≠ Finset.univ) (w : V) :
    (G.closedNeighborFinset w \ U).card ≤
      (G.closedNeighborFinset (G.greedyStep U hU) \ U).card := by
  rw [G.greedyStep_mem_filter U hU]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun x ↦ (G.closedNeighborFinset x \ U).card) (Finset.mem_univ w))

/-- Any vertex `w` achieving the maximum gain at `U` satisfies `greedyStep G U hU ≤ w`. -/
theorem greedyStep_tie_break (G : SimpleGraph V) (U : Finset V) (hU : U ≠ Finset.univ) {w : V}
    (hw : (G.closedNeighborFinset w \ U).card =
      (G.closedNeighborFinset (G.greedyStep U hU) \ U).card) :
    G.greedyStep U hU ≤ w := by
  have hmax := G.greedyStep_mem_filter U hU
  unfold greedyStep
  exact Finset.min'_le _ w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw.trans hmax⟩)

/-- At any non-exhaustive set `U ≠ Finset.univ`, `greedyStep` covers at least one new vertex. -/
theorem one_le_card_sdiff_greedyStep (G : SimpleGraph V) (U : Finset V)
    (hU : U ≠ Finset.univ) :
    1 ≤ (G.closedNeighborFinset (G.greedyStep U hU) \ U).card := by
  obtain ⟨w, hw⟩ := exists_notMem_of_ne_univ hU
  have hmem : w ∈ G.closedNeighborFinset w \ U :=
    Finset.mem_sdiff.mpr ⟨G.self_mem_closedNeighborFinset w, hw⟩
  exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨w, hmem⟩)).trans (G.greedyStep_max_gain U hU w)

/-- If every vertex outside `A` is strictly beaten in uncovered closed-neighborhood gain by some
vertex in `A`, then `G.greedyStep U hU ∈ A`. -/
theorem greedyStep_mem_of_forall_lt (G : SimpleGraph V) (U : Finset V) (hU : U ≠ Finset.univ)
    {A : Finset V} (hA : ∀ w ∉ A,
      ∃ a ∈ A, (G.closedNeighborFinset w \ U).card < (G.closedNeighborFinset a \ U).card) :
    G.greedyStep U hU ∈ A := by
  by_contra hv; obtain ⟨a, _, hlt⟩ := hA _ hv
  exact absurd hlt (not_lt_of_ge (G.greedyStep_max_gain U hU a))

/-- Adding `N_G[greedyStep G U hU]` strictly decreases the number of uncovered vertices. -/
theorem card_sdiff_union_greedyStep_lt (G : SimpleGraph V) (U : Finset V)
    (hU : U ≠ Finset.univ) :
    (Finset.univ \ (U ∪ G.closedNeighborFinset (G.greedyStep U hU))).card <
      (Finset.univ \ U).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left, ?_⟩)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (G.one_le_card_sdiff_greedyStep U hU)
  obtain ⟨hxN, hxU⟩ := Finset.mem_sdiff.mp hx
  intro heq
  have hx_left : x ∈ Finset.univ \ (U ∪ G.closedNeighborFinset (G.greedyStep U hU)) :=
    heq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩
  exact (Finset.mem_sdiff.mp hx_left).2 (Finset.mem_union_right U hxN)

/-- The greedy dominating vertex list generated starting from the already dominated set `U`. -/
noncomputable def greedyDominationListFrom (G : SimpleGraph V) (U : Finset V) : List V :=
  if hU : U = Finset.univ then []
  else
    G.greedyStep U hU :: G.greedyDominationListFrom (U ∪ G.closedNeighborFinset (G.greedyStep U hU))
termination_by (Finset.univ \ U).card
decreasing_by exact G.card_sdiff_union_greedyStep_lt U hU

lemma greedyDominationListFrom_eq_nil_of_eq_univ (G : SimpleGraph V) {U : Finset V}
    (hU : U = Finset.univ) : G.greedyDominationListFrom U = [] := by
  rw [greedyDominationListFrom, dite_eq_left_of_eq_true (eq_true hU)]

@[simp]
lemma greedyDominationListFrom_univ (G : SimpleGraph V) :
    G.greedyDominationListFrom Finset.univ = [] :=
  G.greedyDominationListFrom_eq_nil_of_eq_univ rfl

lemma greedyDominationListFrom_eq_cons_of_ne_univ (G : SimpleGraph V) {U : Finset V}
    (hU : U ≠ Finset.univ) :
    G.greedyDominationListFrom U =
      G.greedyStep U hU ::
        G.greedyDominationListFrom (U ∪ G.closedNeighborFinset (G.greedyStep U hU)) := by
  rw [greedyDominationListFrom, dite_eq_right_of_eq_false (eq_false hU)]

/-- The canonical greedy dominating sequence of `G` (starting from `∅`). -/
noncomputable def greedyDominationSeq (G : SimpleGraph V) : List V :=
  G.greedyDominationListFrom ∅

lemma greedyDominationSeq_def (G : SimpleGraph V) :
    G.greedyDominationSeq = G.greedyDominationListFrom ∅ := rfl

/-- The **greedy domination number** $\gamma_g(G)$ with respect to `LinearOrder V`. -/
noncomputable def greedyDominationNumber (G : SimpleGraph V) : ℕ :=
  G.greedyDominationSeq.length

lemma greedyDominationNumber_def (G : SimpleGraph V) :
    G.greedyDominationNumber = G.greedyDominationSeq.length := rfl

private lemma notMem_greedyDominationListFrom_of_subset (G : SimpleGraph V) :
    ∀ (n : ℕ) (U : Finset V), (Finset.univ \ U).card = n →
      ∀ x : V, G.closedNeighborFinset x ⊆ U → x ∉ G.greedyDominationListFrom U := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hn x hxU
    by_cases hU : U = Finset.univ
    · simp [G.greedyDominationListFrom_eq_nil_of_eq_univ hU]
    · rw [G.greedyDominationListFrom_eq_cons_of_ne_univ hU, List.mem_cons]
      rintro (hxeq | hx_tail)
      · have h0 : (G.closedNeighborFinset (G.greedyStep U hU) \ U).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr (hxeq ▸ hxU))
        have hpos := G.one_le_card_sdiff_greedyStep U hU; omega
      · exact ih _ (hn ▸ G.card_sdiff_union_greedyStep_lt U hU) _ rfl x
          (hxU.trans Finset.subset_union_left) hx_tail

private lemma greedyDominationListFrom_nodup (G : SimpleGraph V) :
    ∀ (n : ℕ) (U : Finset V), (Finset.univ \ U).card = n →
      (G.greedyDominationListFrom U).Nodup := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hn
    by_cases hU : U = Finset.univ
    · simp [G.greedyDominationListFrom_eq_nil_of_eq_univ hU]
    · rw [G.greedyDominationListFrom_eq_cons_of_ne_univ hU, List.nodup_cons]
      exact ⟨G.notMem_greedyDominationListFrom_of_subset _ _ rfl _ Finset.subset_union_right,
        ih _ (hn ▸ G.card_sdiff_union_greedyStep_lt U hU) _ rfl⟩

/-- The greedy dominating sequence has no duplicate vertices. -/
theorem greedyDominationSeq_nodup (G : SimpleGraph V) : G.greedyDominationSeq.Nodup :=
  G.greedyDominationListFrom_nodup _ ∅ rfl

private lemma union_finsetClosedNeighborFinset_listFrom (G : SimpleGraph V) :
    ∀ (n : ℕ) (U : Finset V), (Finset.univ \ U).card = n →
      U ∪ G.finsetClosedNeighborFinset (G.greedyDominationListFrom U).toFinset = Finset.univ := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hn
    by_cases hU : U = Finset.univ
    · subst hU; simp
    · rw [G.greedyDominationListFrom_eq_cons_of_ne_univ hU, List.toFinset_cons]
      have hcov : G.finsetClosedNeighborFinset (insert (G.greedyStep U hU)
          (G.greedyDominationListFrom
            (U ∪ G.closedNeighborFinset (G.greedyStep U hU))).toFinset) =
          G.closedNeighborFinset (G.greedyStep U hU) ∪ G.finsetClosedNeighborFinset
            (G.greedyDominationListFrom
              (U ∪ G.closedNeighborFinset (G.greedyStep U hU))).toFinset := by
        rw [G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset, Finset.biUnion_insert,
          ← G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
      rw [hcov, ← Finset.union_assoc]
      exact ih _ (hn ▸ G.card_sdiff_union_greedyStep_lt U hU) _ rfl

/-- The greedy dominating sequence forms a dominating set of `G`. -/
theorem isDominatingSet_greedyDominationSeq (G : SimpleGraph V) :
    G.IsDominatingSet (G.greedyDominationSeq.toFinset : Set V) := by
  rw [G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ]
  simpa [greedyDominationSeq_def] using G.union_finsetClosedNeighborFinset_listFrom _ ∅ rfl

/-- The greedy domination number upper-bounds the domination number: $\gamma(G) \le \gamma_g(G)$. -/
theorem dominationNumber_le_greedyDominationNumber (G : SimpleGraph V) :
    G.dominationNumber ≤ G.greedyDominationNumber := by
  rw [greedyDominationNumber_def, ← List.toFinset_card_of_nodup G.greedyDominationSeq_nodup]
  exact G.dominationNumber_le_of_isDominatingSet G.isDominatingSet_greedyDominationSeq

/-- The greedy domination number never exceeds the number of vertices. -/
theorem greedyDominationNumber_le_card (G : SimpleGraph V) :
    G.greedyDominationNumber ≤ Fintype.card V := by
  rw [greedyDominationNumber_def, ← List.toFinset_card_of_nodup G.greedyDominationSeq_nodup]
  exact Finset.card_le_univ _

lemma one_le_greedyDominationNumber_of_nonempty [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.greedyDominationNumber :=
  G.one_le_dominationNumber_of_nonempty.trans G.dominationNumber_le_greedyDominationNumber

@[simp]
lemma greedyDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.greedyDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.greedyDominationNumber_le_card.trans_eq Fintype.card_eq_zero)

@[grind =]
lemma greedyDominationNumber_eq_zero_iff (G : SimpleGraph V) :
    G.greedyDominationNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ ?_, fun _ ↦ G.greedyDominationNumber_of_isEmpty⟩
  have h1 := G.one_le_greedyDominationNumber_of_nonempty; omega

private lemma greedyDominationListFrom_bot_eq_sort :
    ∀ (n : ℕ) (U : Finset V), (Finset.univ \ U).card = n →
      (⊥ : SimpleGraph V).greedyDominationListFrom U = (Finset.univ \ U).sort := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hn
    by_cases hU : U = Finset.univ
    · subst hU; simp [(⊥ : SimpleGraph V).greedyDominationListFrom_eq_nil_of_eq_univ rfl]
    · obtain ⟨w, hw⟩ := exists_notMem_of_ne_univ hU
      have hsne : (Finset.univ \ U).Nonempty := ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩
      have hstep : (⊥ : SimpleGraph V).greedyStep U hU = (Finset.univ \ U).min' hsne := by
        have hgain : ((⊥ : SimpleGraph V).closedNeighborFinset
            ((⊥ : SimpleGraph V).greedyStep U hU) \ U).card = 1 := by
          have h1 := (⊥ : SimpleGraph V).one_le_card_sdiff_greedyStep U hU
          have hle : ((⊥ : SimpleGraph V).closedNeighborFinset
              ((⊥ : SimpleGraph V).greedyStep U hU) \ U).card ≤ 1 := by
            rw [closedNeighborFinset_bot]
            exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_singleton _)
          omega
        have hmem : (⊥ : SimpleGraph V).greedyStep U hU ∈ Finset.univ \ U := by
          by_contra hnot
          have hsub : {(⊥ : SimpleGraph V).greedyStep U hU} \ U = ∅ :=
            Finset.sdiff_eq_empty_iff_subset.mpr
              (Finset.singleton_subset_iff.mpr (by simpa using hnot))
          rw [closedNeighborFinset_bot, hsub, Finset.card_empty] at hgain; omega
        have hnotU := (Finset.mem_sdiff.mp (Finset.min'_mem _ hsne)).2
        have hmin : ((⊥ : SimpleGraph V).closedNeighborFinset
            ((Finset.univ \ U).min' hsne) \ U).card = 1 := by
          rw [closedNeighborFinset_bot,
            show ({(Finset.univ \ U).min' hsne} : Finset V) \ U = {(Finset.univ \ U).min' hsne}
              from by ext y; simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact
                ⟨(·.1), fun hy ↦ ⟨hy, hy ▸ hnotU⟩⟩, Finset.card_singleton]
        exact le_antisymm ((⊥ : SimpleGraph V).greedyStep_tie_break U hU (hmin.trans hgain.symm))
          (Finset.min'_le _ _ hmem)
      have hsdiff : Finset.univ \ (U ∪ (⊥ : SimpleGraph V).closedNeighborFinset
          ((⊥ : SimpleGraph V).greedyStep U hU)) =
          (Finset.univ \ U).erase ((Finset.univ \ U).min' hsne) := by
        rw [hstep, closedNeighborFinset_bot]; ext x; simp
      rw [(⊥ : SimpleGraph V).greedyDominationListFrom_eq_cons_of_ne_univ hU,
        ih _ (hn ▸ (⊥ : SimpleGraph V).card_sdiff_union_greedyStep_lt U hU) _ rfl, hsdiff, hstep]
      have hnodup : ((Finset.univ \ U).min' hsne ::
          ((Finset.univ \ U).erase ((Finset.univ \ U).min' hsne)).sort).Nodup := by
        rw [List.nodup_cons, Finset.mem_sort]
        exact ⟨Finset.notMem_erase _ _, Finset.sort_nodup _ _⟩
      have htoFinset : ((Finset.univ \ U).min' hsne ::
          ((Finset.univ \ U).erase ((Finset.univ \ U).min' hsne)).sort).toFinset =
          Finset.univ \ U := by
        ext x; simp only [List.mem_toFinset, List.mem_cons, Finset.mem_sort, Finset.mem_erase]
        exact ⟨fun h ↦ h.elim (· ▸ Finset.min'_mem _ hsne) (·.2), fun hx ↦
          (eq_or_ne x ((Finset.univ \ U).min' hsne)).elim Or.inl (fun h ↦ Or.inr ⟨h, hx⟩)⟩
      have hsort := (List.toFinset_sort (· ≤ ·) hnodup).mpr (List.pairwise_cons.mpr
        ⟨fun b hb ↦ Finset.min'_le _ _ (Finset.mem_of_mem_erase ((Finset.mem_sort _).mp hb)),
          Finset.pairwise_sort _ _⟩)
      rw [htoFinset] at hsort; exact hsort.symm

/-- On $\overline{K_V}$, the greedy sequence sorts all vertices in increasing order. -/
theorem greedyDominationSeq_bot :
    (⊥ : SimpleGraph V).greedyDominationSeq = (Finset.univ : Finset V).sort := by
  simpa [greedyDominationSeq_def] using greedyDominationListFrom_bot_eq_sort _ ∅ rfl

@[simp]
lemma greedyDominationNumber_bot :
    (⊥ : SimpleGraph V).greedyDominationNumber = Fintype.card V := by
  rw [greedyDominationNumber_def, greedyDominationSeq_bot, Finset.length_sort, Finset.card_univ]

/-- On $K_V$ (`Nonempty V`), the greedy sequence consists of the minimum vertex alone. -/
theorem greedyDominationSeq_top [Nonempty V] :
    (⊤ : SimpleGraph V).greedyDominationSeq =
      [(Finset.univ : Finset V).min' Finset.univ_nonempty] := by
  have hne : (∅ : Finset V) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  have hstep : (⊤ : SimpleGraph V).greedyStep ∅ hne =
      (Finset.univ : Finset V).min' Finset.univ_nonempty :=
    le_antisymm
      ((⊤ : SimpleGraph V).greedyStep_tie_break ∅ hne (by simp [closedNeighborFinset_top]))
      (Finset.min'_le _ _ (Finset.mem_univ _))
  rw [greedyDominationSeq_def, (⊤ : SimpleGraph V).greedyDominationListFrom_eq_cons_of_ne_univ hne,
    hstep, closedNeighborFinset_top, Finset.empty_union, greedyDominationListFrom_univ]

@[simp]
lemma greedyDominationNumber_top [Nonempty V] :
    (⊤ : SimpleGraph V).greedyDominationNumber = 1 := by
  rw [greedyDominationNumber_def, greedyDominationSeq_top, List.length_singleton]

private lemma Iso.greedyDominationListFrom_eq {W : Type*} [Fintype W] [LinearOrder W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (he : ∀ x y : V, x ≤ y ↔ e x ≤ e y) :
    ∀ (n : ℕ) (U : Finset V), (Finset.univ \ U).card = n →
      (G.greedyDominationListFrom U).map e =
        H.greedyDominationListFrom (U.map e.toEquiv.toEmbedding) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hn
    have hmap_univ : U.map e.toEquiv.toEmbedding = Finset.univ ↔ U = Finset.univ := by
      simp only [Finset.eq_univ_iff_forall, Finset.mem_map, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv]
      exact ⟨fun h x ↦ let ⟨y, hy, hyx⟩ := h (e x); e.injective hyx ▸ hy,
        fun h w ↦ ⟨e.symm w, h _, e.apply_symm_apply w⟩⟩
    by_cases hU : U = Finset.univ
    · rw [G.greedyDominationListFrom_eq_nil_of_eq_univ hU,
        H.greedyDominationListFrom_eq_nil_of_eq_univ (hmap_univ.mpr hU), List.map_nil]
    · have hU' : U.map e.toEquiv.toEmbedding ≠ Finset.univ := mt hmap_univ.mp hU
      have hfin_map : ∀ w : V, H.closedNeighborFinset (e w) =
          (G.closedNeighborFinset w).map e.toEquiv.toEmbedding := fun w ↦ by
        rw [← Finset.coe_inj, Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
          coe_closedNeighborFinset, coe_closedNeighborFinset, e.image_closedNeighborSet w]
      have hcard_eq : ∀ w : V, (H.closedNeighborFinset (e w) \ U.map e.toEquiv.toEmbedding).card =
          (G.closedNeighborFinset w \ U).card := fun w ↦ by
        rw [hfin_map w, ← Finset.map_sdiff, Finset.card_map]
      have hstep : e (G.greedyStep U hU) =
          H.greedyStep (U.map e.toEquiv.toEmbedding) hU' := by
        let v' := H.greedyStep (U.map e.toEquiv.toEmbedding) hU'
        have hmaxG : (G.closedNeighborFinset (e.symm v') \ U).card =
            (G.closedNeighborFinset (G.greedyStep U hU) \ U).card := by
          refine le_antisymm (G.greedyStep_max_gain U hU (e.symm v')) ?_
          rw [← hcard_eq (e.symm v'), ← hcard_eq (G.greedyStep U hU), e.apply_symm_apply v']
          exact H.greedyStep_max_gain (U.map e.toEquiv.toEmbedding) hU' (e (G.greedyStep U hU))
        have hmaxH : (H.closedNeighborFinset (e (G.greedyStep U hU)) \
            U.map e.toEquiv.toEmbedding).card =
            (H.closedNeighborFinset v' \ U.map e.toEquiv.toEmbedding).card := by
          simpa only [← hcard_eq, e.apply_symm_apply v'] using hmaxG.symm
        have hle₁ : e (G.greedyStep U hU) ≤ v' := by
          simpa only [e.apply_symm_apply v'] using (he _ _).mp (G.greedyStep_tie_break U hU hmaxG)
        exact le_antisymm hle₁ (H.greedyStep_tie_break (U.map e.toEquiv.toEmbedding) hU' hmaxH)
      rw [G.greedyDominationListFrom_eq_cons_of_ne_univ hU,
        H.greedyDominationListFrom_eq_cons_of_ne_univ hU', List.map_cons, hstep,
        ih _ (hn ▸ G.card_sdiff_union_greedyStep_lt U hU) _ rfl, ← hstep, hfin_map,
        Finset.map_union]

/-- An order-preserving graph isomorphism preserves `greedyDominationSeq` up to mapping by `e`. -/
theorem Iso.greedyDominationSeq_map {W : Type*} [Fintype W] [LinearOrder W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (he : ∀ x y : V, x ≤ y ↔ e x ≤ e y) :
    G.greedyDominationSeq.map e = H.greedyDominationSeq := by
  simpa [greedyDominationSeq_def] using Iso.greedyDominationListFrom_eq e he _ ∅ rfl

/-- An order-preserving graph isomorphism preserves `greedyDominationNumber`. -/
theorem Iso.greedyDominationNumber_eq {W : Type*} [Fintype W] [LinearOrder W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (he : ∀ x y : V, x ≤ y ↔ e x ≤ e y) :
    G.greedyDominationNumber = H.greedyDominationNumber := by
  rw [greedyDominationNumber_def, greedyDominationNumber_def, ← List.length_map e,
    Iso.greedyDominationSeq_map e he]

end GreedySeq

/-! ### 2. Stepwise Trace and Footprint Partition API -/

section TraceFootprint

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The set of vertices already dominated before step `k` of `G.greedyDominationSeq`. -/
noncomputable def greedyDomBefore (G : SimpleGraph V) (k : ℕ) : Finset V :=
  G.finsetClosedNeighborFinset (G.greedyDominationSeq.take k).toFinset

lemma greedyDomBefore_def (G : SimpleGraph V) (k : ℕ) :
    G.greedyDomBefore k = G.finsetClosedNeighborFinset (G.greedyDominationSeq.take k).toFinset :=
  rfl

@[simp]
lemma greedyDomBefore_zero (G : SimpleGraph V) : G.greedyDomBefore 0 = ∅ := by
  simp [greedyDomBefore_def]

lemma greedyDomBefore_succ (G : SimpleGraph V) {k : ℕ} (hk : k < G.greedyDominationSeq.length) :
    G.greedyDomBefore (k + 1) =
      G.greedyDomBefore k ∪ G.closedNeighborFinset G.greedyDominationSeq[k] := by
  rw [greedyDomBefore_def, greedyDomBefore_def, List.take_add_one, List.getElem?_eq_getElem hk,
    Option.toList_some, List.toFinset_append,
    G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset,
    G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset, Finset.union_biUnion]
  simp

lemma greedyDomBefore_mono (G : SimpleGraph V) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    G.greedyDomBefore k₁ ⊆ G.greedyDomBefore k₂ := by
  rw [greedyDomBefore_def, greedyDomBefore_def,
    G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset,
    G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
  refine Finset.biUnion_subset_biUnion_of_subset_left _ fun x hx ↦ ?_
  rw [List.mem_toFinset] at hx ⊢
  exact (List.take_isPrefix_take.mpr (Or.inl h)).subset hx

lemma greedyDomBefore_eq_univ_of_length_le (G : SimpleGraph V) {k : ℕ}
    (hk : G.greedyDominationSeq.length ≤ k) : G.greedyDomBefore k = Finset.univ := by
  rw [greedyDomBefore_def, List.take_of_length_le hk]
  exact (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ _).mp
    G.isDominatingSet_greedyDominationSeq

@[simp]
lemma greedyDomBefore_length (G : SimpleGraph V) :
    G.greedyDomBefore G.greedyDominationSeq.length = Finset.univ :=
  G.greedyDomBefore_eq_univ_of_length_le le_rfl

private lemma greedyDominationListFrom_step_aux (G : SimpleGraph V) :
    ∀ (k : ℕ) (U : Finset V) (hk : k < (G.greedyDominationListFrom U).length),
      ∃ hne : U ∪ G.finsetClosedNeighborFinset
          ((G.greedyDominationListFrom U).take k).toFinset ≠ Finset.univ,
        (G.greedyDominationListFrom U)[k] =
          G.greedyStep (U ∪ G.finsetClosedNeighborFinset
            ((G.greedyDominationListFrom U).take k).toFinset) hne := by
  intro k; induction k with
  | zero =>
    intro U hk
    have hU : U ≠ Finset.univ := fun heq ↦ by
      rw [G.greedyDominationListFrom_eq_nil_of_eq_univ heq] at hk; simp at hk
    have hne : U ∪ G.finsetClosedNeighborFinset
        ((G.greedyDominationListFrom U).take 0).toFinset ≠ Finset.univ := by simpa
    refine ⟨hne, ?_⟩
    have hget : (G.greedyDominationListFrom U)[0] = G.greedyStep U hU := by
      simp [G.greedyDominationListFrom_eq_cons_of_ne_univ hU]
    exact hget.trans (G.greedyStep_congr (by simp) hU hne)
  | succ k ih =>
    intro U hk
    have hU : U ≠ Finset.univ := fun heq ↦ by
      rw [G.greedyDominationListFrom_eq_nil_of_eq_univ heq] at hk; simp at hk
    let v := G.greedyStep U hU
    let U' := U ∪ G.closedNeighborFinset v
    have hk' : k < (G.greedyDominationListFrom U').length := by
      dsimp only [U', v]
      rw [G.greedyDominationListFrom_eq_cons_of_ne_univ hU, List.length_cons] at hk
      omega
    obtain ⟨hne', hget'⟩ := ih U' hk'
    have hunion : U ∪ G.finsetClosedNeighborFinset
        ((G.greedyDominationListFrom U).take (k + 1)).toFinset =
        U' ∪ G.finsetClosedNeighborFinset ((G.greedyDominationListFrom U').take k).toFinset := by
      have htake : (G.greedyDominationListFrom U).take (k + 1) =
          v :: (G.greedyDominationListFrom U').take k := by
        simp [G.greedyDominationListFrom_eq_cons_of_ne_univ hU, List.take_succ_cons, v, U']
      rw [htake, List.toFinset_cons, G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset,
        Finset.biUnion_insert, ← G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset,
        ← Finset.union_assoc]
    have hne : U ∪ G.finsetClosedNeighborFinset
        ((G.greedyDominationListFrom U).take (k + 1)).toFinset ≠ Finset.univ := by rwa [hunion]
    refine ⟨hne, ?_⟩
    have hget_lhs : (G.greedyDominationListFrom U)[k + 1] =
        (G.greedyDominationListFrom U')[k] := by
      simp [G.greedyDominationListFrom_eq_cons_of_ne_univ hU, v, U']
    exact (hget_lhs.trans hget').trans (G.greedyStep_congr hunion.symm hne' hne)

lemma greedyDomBefore_ne_univ (G : SimpleGraph V) {k : ℕ}
    (hk : k < G.greedyDominationSeq.length) : G.greedyDomBefore k ≠ Finset.univ := by
  simpa [greedyDomBefore_def, greedyDominationSeq_def] using
    (G.greedyDominationListFrom_step_aux k ∅ hk).1

lemma greedyDominationSeq_getElem_eq_greedyStep (G : SimpleGraph V) {k : ℕ}
    (hk : k < G.greedyDominationSeq.length) :
    G.greedyDominationSeq[k] =
      G.greedyStep (G.greedyDomBefore k) (G.greedyDomBefore_ne_univ hk) :=
  (G.greedyDominationListFrom_step_aux k ∅ hk).2.trans
    (G.greedyStep_congr (by simp [greedyDomBefore_def, greedyDominationSeq_def]) _ _)

/-- The **greedy footprint** at step `k`: `N_G[v_k] \ greedyDomBefore k`. -/
noncomputable def greedyFootprint (G : SimpleGraph V)
    (k : Fin G.greedyDominationSeq.length) : Finset V :=
  G.closedNeighborFinset G.greedyDominationSeq[k] \ G.greedyDomBefore k

lemma greedyFootprint_def (G : SimpleGraph V) (k : Fin G.greedyDominationSeq.length) :
    G.greedyFootprint k = G.closedNeighborFinset G.greedyDominationSeq[k] \ G.greedyDomBefore k :=
  rfl

lemma greedyFootprint_eq_sdiff (G : SimpleGraph V) (k : Fin G.greedyDominationSeq.length) :
    G.greedyFootprint k = G.greedyDomBefore (k.1 + 1) \ G.greedyDomBefore k.1 := by
  rw [greedyFootprint_def, G.greedyDomBefore_succ k.2]
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Fin.getElem_fin]; tauto

/-- Every step of the greedy algorithm covers at least one new vertex. -/
theorem one_le_card_greedyFootprint (G : SimpleGraph V) (k : Fin G.greedyDominationSeq.length) :
    1 ≤ (G.greedyFootprint k).card := by
  rw [greedyFootprint_def, Fin.getElem_fin, G.greedyDominationSeq_getElem_eq_greedyStep k.2]
  exact G.one_le_card_sdiff_greedyStep (G.greedyDomBefore k.1) (G.greedyDomBefore_ne_univ k.2)

/-- Distinct greedy steps have pairwise disjoint footprints. -/
theorem disjoint_greedyFootprint (G : SimpleGraph V) :
    Pairwise fun k₁ k₂ : Fin G.greedyDominationSeq.length ↦
      Disjoint (G.greedyFootprint k₁) (G.greedyFootprint k₂) := by
  intro k₁ k₂ hne
  wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
  · exact (this hne.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt)
      (fun h ↦ hne (Fin.ext h.symm)))).symm
  rw [greedyFootprint_eq_sdiff, greedyFootprint_eq_sdiff]
  exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
    (Finset.mem_sdiff.mp hx₂).2 (G.greedyDomBefore_mono hlt (Finset.mem_sdiff.mp hx₁).1)

private lemma biUnion_Ico_greedyDomBefore_eq (G : SimpleGraph V) :
    ∀ m ≤ G.greedyDominationSeq.length,
      (Finset.range m).biUnion (fun i ↦ G.greedyDomBefore (i + 1) \ G.greedyDomBefore i) =
        G.greedyDomBefore m
  | 0, _ => by simp
  | m + 1, hm => by
    rw [Finset.range_add_one, Finset.biUnion_insert,
      biUnion_Ico_greedyDomBefore_eq G m (Nat.le_of_succ_le hm)]
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hx ↦ hx.1) (fun hx ↦ G.greedyDomBefore_mono (Nat.le_succ m) hx),
      fun hx ↦ by by_cases hx' : x ∈ G.greedyDomBefore m <;> tauto⟩

/-- The greedy footprints partition the entire vertex set `V`. -/
theorem biUnion_greedyFootprint_eq_univ (G : SimpleGraph V) :
    (Finset.univ : Finset (Fin G.greedyDominationSeq.length)).biUnion G.greedyFootprint =
      Finset.univ := by
  have hrange :
      (Finset.univ : Finset (Fin G.greedyDominationSeq.length)).biUnion G.greedyFootprint =
        (Finset.range G.greedyDominationSeq.length).biUnion
          (fun i ↦ G.greedyDomBefore (i + 1) \ G.greedyDomBefore i) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
      greedyFootprint_eq_sdiff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, k.2, hk⟩, fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, hx⟩⟩
  rw [hrange, biUnion_Ico_greedyDomBefore_eq G _ le_rfl, greedyDomBefore_length]

/-- The cardinalities of the greedy footprints sum to `Fintype.card V`. -/
theorem sum_card_greedyFootprint_eq_card (G : SimpleGraph V) :
    ∑ k : Fin G.greedyDominationSeq.length, (G.greedyFootprint k).card = Fintype.card V := by
  rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ G.disjoint_greedyFootprint hne),
    G.biUnion_greedyFootprint_eq_univ, Finset.card_univ]

/-- Optimality of the greedy choice at step `k`: every vertex `w` satisfies
`#(N_G[w] \ greedyDomBefore k) ≤ #(greedyFootprint k)`. -/
theorem card_sdiff_greedyDomBefore_le_card_greedyFootprint (G : SimpleGraph V)
    (k : Fin G.greedyDominationSeq.length) (w : V) :
    (G.closedNeighborFinset w \ G.greedyDomBefore k.1).card ≤ (G.greedyFootprint k).card := by
  rw [greedyFootprint_def, Fin.getElem_fin, G.greedyDominationSeq_getElem_eq_greedyStep k.2]
  exact G.greedyStep_max_gain (G.greedyDomBefore k.1) (G.greedyDomBefore_ne_univ k.2) w

/-- The cardinalities of greedy footprints are non-increasing along the greedy sequence. -/
theorem card_greedyFootprint_antitone (G : SimpleGraph V) :
    ∀ ⦃k₁ k₂ : Fin G.greedyDominationSeq.length⦄,
      k₁ ≤ k₂ → (G.greedyFootprint k₂).card ≤ (G.greedyFootprint k₁).card := by
  intro k₁ k₂ hk
  have hsub : G.greedyFootprint k₂ ⊆
      G.closedNeighborFinset G.greedyDominationSeq[k₂] \ G.greedyDomBefore k₁.1 :=
    Finset.sdiff_subset_sdiff Finset.Subset.rfl (G.greedyDomBefore_mono hk)
  exact (Finset.card_le_card hsub).trans
    (G.card_sdiff_greedyDomBefore_le_card_greedyFootprint k₁ G.greedyDominationSeq[k₂])

end TraceFootprint

/-! ### 3. Johnson–Lovász–Schrijver Greedy Ratio Bound -/

section RatioBound

variable {V : Type*} [Fintype V] [LinearOrder V]

private noncomputable def firstDomIdx (G : SimpleGraph V) (v : V) :
    Fin G.greedyDominationSeq.length := by
  classical
  exact Classical.choose (Finset.mem_biUnion.mp (by
    rw [G.biUnion_greedyFootprint_eq_univ]; exact Finset.mem_univ v))

private lemma mem_greedyFootprint_firstDomIdx (G : SimpleGraph V) (v : V) :
    v ∈ G.greedyFootprint (G.firstDomIdx v) := by
  classical
  exact (Classical.choose_spec (Finset.mem_biUnion.mp (by
    rw [G.biUnion_greedyFootprint_eq_univ]; exact Finset.mem_univ v))).2

private lemma firstDomIdx_eq_iff (G : SimpleGraph V) {v : V}
    {k : Fin G.greedyDominationSeq.length} :
    G.firstDomIdx v = k ↔ v ∈ G.greedyFootprint k := by
  refine ⟨fun h ↦ h ▸ G.mem_greedyFootprint_firstDomIdx v, fun hmem ↦ ?_⟩
  by_contra hne
  exact (Finset.disjoint_left.mp (G.disjoint_greedyFootprint hne))
    (G.mem_greedyFootprint_firstDomIdx v) hmem

private lemma le_firstDomIdx_iff (G : SimpleGraph V) {v : V}
    {k : Fin G.greedyDominationSeq.length} :
    k ≤ G.firstDomIdx v ↔ v ∉ G.greedyDomBefore k.1 := by
  have hv := G.mem_greedyFootprint_firstDomIdx v
  rw [G.greedyFootprint_eq_sdiff] at hv
  obtain ⟨hv_in, hv_out⟩ := Finset.mem_sdiff.mp hv
  exact ⟨fun hle hmem ↦ hv_out (G.greedyDomBefore_mono hle hmem), fun hnot ↦ by
    by_contra hlt; exact hnot (G.greedyDomBefore_mono (not_le.mp hlt) hv_in)⟩

private lemma exists_list_closedNeighborFinset_sorted (G : SimpleGraph V) (v : V) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = G.closedNeighborFinset v ∧
      l.length = (G.closedNeighborFinset v).card ∧
      ∀ ⦃i j : ℕ⦄ (hi : i < l.length) (hj : j < l.length),
        i ≤ j → G.firstDomIdx l[i] ≤ G.firstDomIdx l[j] := by
  classical
  let r : V → V → Prop := fun x y ↦
    G.firstDomIdx x < G.firstDomIdx y ∨ (G.firstDomIdx x = G.firstDomIdx y ∧ x ≤ y)
  have htrans : IsTrans V r := ⟨fun a b c hab hbc ↦ by
    rcases hab with h₁ | ⟨e₁, le₁⟩ <;> rcases hbc with h₂ | ⟨e₂, le₂⟩
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inl (e₂ ▸ h₁)
    · exact Or.inl (e₁ ▸ h₂)
    · exact Or.inr ⟨e₁.trans e₂, le₁.trans le₂⟩⟩
  have hanti : Std.Antisymm r := ⟨fun a b hab hba ↦ by
    rcases hab with h₁ | ⟨_, le₁⟩ <;> rcases hba with h₂ | ⟨_, le₂⟩
    · exact absurd (h₁.trans h₂) (lt_irrefl _)
    · exact absurd h₁ (by simp_all)
    · exact absurd h₂ (by simp_all)
    · exact le_antisymm le₁ le₂⟩
  have htot : Std.Total r := ⟨fun a b ↦ by
    rcases lt_trichotomy (G.firstDomIdx a) (G.firstDomIdx b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact (le_total a b).elim (fun h ↦ Or.inl (Or.inr ⟨heq, h⟩))
        fun h ↦ Or.inr (Or.inr ⟨heq.symm, h⟩)
    · exact Or.inr (Or.inl hgt)⟩
  let l := @Finset.sort V (G.closedNeighborFinset v) r inferInstance htrans hanti htot
  have hpair := @Finset.pairwise_sort V (G.closedNeighborFinset v) r inferInstance htrans hanti htot
  refine ⟨l, Finset.sort_nodup _ _, Finset.sort_toFinset _ _, Finset.length_sort _, ?_⟩
  intro i j hi hj hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rcases (List.pairwise_iff_getElem.mp hpair) i j hi hj hlt with h | ⟨heq, _⟩
    · exact h.le
    · exact heq.le

private lemma sum_fin_inv_sub_eq_harmonic (p : ℕ) :
    ∑ i : Fin p, ((p - i.1 : ℕ) : ℝ)⁻¹ = (harmonic p : ℝ) := by
  have hbij : ∑ i : Fin p, ((p - i.1 : ℕ) : ℝ)⁻¹ = ∑ j ∈ Finset.Icc 1 p, (j : ℝ)⁻¹ := by
    refine Finset.sum_bij (fun (i : Fin p) _ ↦ p - i.1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le p i.1⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
    exact ⟨⟨p - j, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  rw [hbij, harmonic_eq_sum_Icc, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Rat.cast_inv, Rat.cast_natCast]

/-- **Johnson–Lovász–Schrijver greedy ratio bound**: for every finite simple graph `G` with a
vertex linear order, $\gamma_g(G) \le (1 + \ln(1 + \Delta(G)))\,\gamma_f(G)$. -/
theorem greedyDominationNumber_le_one_add_log_mul_fracDominationNumber
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.greedyDominationNumber : ℝ) ≤
      (1 + Real.log (1 + (G.maxDegree : ℝ))) * G.fracDominationNumber := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  let w : V → ℝ := fun u ↦ 1 / ((G.greedyFootprint (G.firstDomIdx u)).card : ℝ)
  have hw_sum : ∑ u : V, w u = (G.greedyDominationNumber : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset (Fin G.greedyDominationSeq.length)))
      (g := G.firstDomIdx) (f := w) fun _ _ ↦ Finset.mem_univ _]
    have hterm : ∀ k : Fin G.greedyDominationSeq.length,
        ∑ u ∈ (Finset.univ : Finset V).filter (fun u ↦ G.firstDomIdx u = k), w u = 1 := by
      intro k
      have hfilt : (Finset.univ : Finset V).filter (fun u ↦ G.firstDomIdx u = k) =
          G.greedyFootprint k := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.firstDomIdx_eq_iff]
      have hcon : ∑ u ∈ G.greedyFootprint k, w u =
          ∑ _ ∈ G.greedyFootprint k, (1 / ((G.greedyFootprint k).card : ℝ)) :=
        Finset.sum_congr rfl fun u hu ↦ by dsimp only [w]; rw [G.firstDomIdx_eq_iff.mpr hu]
      rw [hfilt, hcon, Finset.sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel (Nat.cast_pos.mpr (G.one_le_card_greedyFootprint k)).ne'
    simp [Finset.sum_congr rfl fun k _ ↦ hterm k, greedyDominationNumber_def]
  have hw_neigh : ∀ v : V,
      G.closedNeighborSum w v ≤ 1 + Real.log (1 + (G.maxDegree : ℝ)) := by
    intro v
    obtain ⟨l, hl_nodup, hl_finset, hl_len, hl_mono⟩ := G.exists_list_closedNeighborFinset_sorted v
    have hp_eq : l.length = 1 + G.degree v := by
      have hnc : (G.closedNeighborFinset v).card = (G.closedNeighborSet v).ncard := by
        rw [← Set.ncard_coe_finset, coe_closedNeighborFinset]
      rw [hl_len, hnc, G.ncard_closedNeighborSet_eq_degree_add_one, add_comm]
    have hl_sum : G.closedNeighborSum w v = ∑ i : Fin l.length, w l[i.1] := by
      rw [closedNeighborSum_eq_sum_closedNeighborFinset, ← hl_finset]
      refine Finset.sum_bij (fun (i : Fin l.length) _ ↦ l[i.1])
        (fun i _ ↦ List.mem_toFinset.mpr (List.getElem_mem i.2))
        (fun i₁ _ i₂ _ h ↦ Fin.ext (hl_nodup.getElem_inj_iff.mp h))
        (fun u hu ↦ let ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
          ⟨⟨i, hi⟩, Finset.mem_univ _, heq⟩) (fun _ _ ↦ rfl) |>.symm
    have hterm_le : ∀ i : Fin l.length, w l[i.1] ≤ ((l.length - i.1 : ℕ) : ℝ)⁻¹ := by
      intro i; let k := G.firstDomIdx l[i.1]
      have hf_mem : ∀ j ∈ Finset.univ.filter (fun j : Fin l.length ↦ i.1 ≤ j.1),
          l[j.1] ∈ G.closedNeighborFinset v \ G.greedyDomBefore k.1 := fun j hj ↦
        Finset.mem_sdiff.mpr ⟨by rw [← hl_finset, List.mem_toFinset]; exact List.getElem_mem j.2,
          by rw [← G.le_firstDomIdx_iff]; exact hl_mono i.2 j.2 (Finset.mem_filter.mp hj).2⟩
      have hcard_dom : (Finset.univ.filter fun j : Fin l.length ↦ i.1 ≤ j.1).card =
          l.length - i.1 := by
        have heq : (Finset.univ.filter fun j : Fin l.length ↦ i.1 ≤ j.1) =
            (Finset.Ico i.1 l.length).attachFin (fun m hm ↦ (Finset.mem_Ico.mp hm).2) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
            Finset.mem_Ico]; exact ⟨fun h ↦ ⟨h, j.2⟩, fun h ↦ h.1⟩
        rw [heq, Finset.card_attachFin, Nat.card_Ico]
      have hfoot_le : l.length - i.1 ≤ (G.greedyFootprint k).card :=
        hcard_dom ▸ (Finset.card_le_card_of_injOn (fun j : Fin l.length ↦ l[j.1])
          hf_mem (fun j₁ _ j₂ _ heq ↦ Fin.ext (hl_nodup.getElem_inj_iff.mp heq))).trans
          (G.card_sdiff_greedyDomBefore_le_card_greedyFootprint k v)
      dsimp only [w]; rw [one_div]
      exact inv_anti₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.2)) (Nat.cast_le.mpr hfoot_le)
    have hhar : G.closedNeighborSum w v ≤ (harmonic l.length : ℝ) := by
      rw [hl_sum, ← sum_fin_inv_sub_eq_harmonic l.length]
      exact Finset.sum_le_sum fun i _ ↦ hterm_le i
    refine hhar.trans ((harmonic_le_one_add_log l.length).trans ?_)
    have hdeg_le : (l.length : ℝ) ≤ 1 + (G.maxDegree : ℝ) := by
      rw [hp_eq]; push_cast; linarith [Nat.cast_le (α := ℝ).mpr (G.degree_le_maxDegree v)]
    gcongr; exact Nat.cast_pos.mpr (by omega : 0 < l.length)
  let C : ℝ := 1 + Real.log (1 + (G.maxDegree : ℝ))
  have hln : 0 ≤ Real.log (1 + (G.maxDegree : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) G.maxDegree])
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  let g : V → ℝ := fun u ↦ w u / C
  have hg : G.IsFracPacking g := by
    rw [isFracPacking_iff_nonneg_closedNeighborSum_le_one]
    refine ⟨fun u ↦ div_nonneg (by dsimp [w]; positivity) hC_pos.le, fun v ↦ ?_⟩
    rw [show g = (C⁻¹) • w from funext fun u ↦ by dsimp [g]; ring,
      closedNeighborSum_smul, inv_mul_le_iff₀ hC_pos, mul_one]
    exact hw_neigh v
  have hpack := hg.sum_le_fracDominationNumber
  rw [show ∑ u : V, g u = (G.greedyDominationNumber : ℝ) / C by
    dsimp only [g]; rw [← Finset.sum_div, hw_sum], div_le_iff₀ hC_pos] at hpack
  simpa only [C, mul_comm] using hpack

/-- Ratio form of the Johnson–Lovász–Schrijver bound on nonempty graphs:
$\gamma_g(G) / \gamma_f(G) \le 1 + \ln(1 + \Delta(G))$. -/
theorem greedyDominationNumber_div_fracDominationNumber_le
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.greedyDominationNumber : ℝ) / G.fracDominationNumber ≤
      1 + Real.log (1 + (G.maxDegree : ℝ)) :=
  (div_le_iff₀ (lt_of_lt_of_le zero_lt_one G.one_le_fracDominationNumber_of_nonempty)).mpr
    G.greedyDominationNumber_le_one_add_log_mul_fracDominationNumber

end RatioBound

/-! ### 4. Clark–Shekhtman–Suen–Fisher (CSSF) Bound and Asymptotics -/

section CSSF

/-- The Clark–Shekhtman–Suen–Fisher (CSSF) factor:
$c_{\mathrm{CSSF}}(\delta) = 1 - \prod_{i=1}^{\delta+1} \frac{i\delta}{i\delta + 1}$. -/
noncomputable def cssfFactor (δ : ℕ) : ℝ :=
  1 - ∏ i ∈ Finset.Icc 1 (δ + 1), ((i * δ : ℕ) : ℝ) / ((i * δ + 1 : ℕ) : ℝ)

lemma cssfFactor_def (δ : ℕ) :
    cssfFactor δ =
      1 - ∏ i ∈ Finset.Icc 1 (δ + 1), ((i * δ : ℕ) : ℝ) / ((i * δ + 1 : ℕ) : ℝ) := rfl

@[simp] theorem cssfFactor_zero : cssfFactor 0 = 1 := by rw [cssfFactor_def]; simp

@[simp] theorem cssfFactor_one : cssfFactor 1 = 2 / 3 := by
  rw [cssfFactor_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
    Finset.prod_pair (by decide)]
  norm_num

private lemma prod_nonneg_le_one (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (s : Finset ℕ) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine ⟨mul_nonneg (hf a).1 ih.1, ?_⟩
    calc f a * ∏ i ∈ s, f i ≤ 1 * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right (hf a).2 ih.1
      _ = ∏ i ∈ s, f i := one_mul _
      _ ≤ 1 := ih.2

/-- The CSSF factor is always nonnegative. -/
theorem cssfFactor_nonneg (δ : ℕ) : 0 ≤ cssfFactor δ := by
  rw [cssfFactor_def, sub_nonneg]
  refine (prod_nonneg_le_one _ (fun i ↦ ⟨by positivity, ?_⟩) _).2
  rw [div_le_one (by positivity)]; push_cast; linarith

/-- The CSSF factor never exceeds `1`. -/
theorem cssfFactor_le_one (δ : ℕ) : cssfFactor δ ≤ 1 := by
  rw [cssfFactor_def, sub_le_self_iff]; exact Finset.prod_nonneg fun i _ ↦ by positivity

private lemma cssf_log_bounds {δ : ℕ} (hδ : 1 ≤ δ) :
    let P : ℝ := ∏ i ∈ Finset.Icc 1 (δ + 1), ((i * δ : ℕ) : ℝ) / ((i * δ + 1 : ℕ) : ℝ)
    0 < P ∧ (harmonic (δ + 1) : ℝ) / (2 * (δ : ℝ)) ≤ -Real.log P ∧
      -Real.log P ≤ (harmonic (δ + 1) : ℝ) / (δ : ℝ) := by
  intro P
  have hterm_pos : ∀ i ∈ Finset.Icc 1 (δ + 1),
      0 < ((i * δ : ℕ) : ℝ) / ((i * δ + 1 : ℕ) : ℝ) := fun i hi ↦ by
    have hmul : 0 < i * δ := Nat.mul_pos (Finset.mem_Icc.mp hi).1 hδ; positivity
  have hP_pos : 0 < P := Finset.prod_pos hterm_pos
  have hu_eq : -Real.log P =
      ∑ i ∈ Finset.Icc 1 (δ + 1), Real.log (1 + 1 / ((i * δ : ℕ) : ℝ)) := by
    rw [Real.log_prod fun i hi ↦ (hterm_pos i hi).ne', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
    have hδ0 : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.log_inv, inv_div]; congr 1; push_cast; field_simp [hi0, hδ0]
  have hlog_step : ∀ i ∈ Finset.Icc 1 (δ + 1),
      1 / (2 * ((i * δ : ℕ) : ℝ)) ≤ Real.log (1 + 1 / ((i * δ : ℕ) : ℝ)) ∧
        Real.log (1 + 1 / ((i * δ : ℕ) : ℝ)) ≤ 1 / ((i * δ : ℕ) : ℝ) := by
    intro i hi
    have hmul1 : (1 : ℝ) ≤ ((i * δ : ℕ) : ℝ) :=
      by exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Finset.mem_Icc.mp hi).1 hδ)
    have hpos : (0 : ℝ) < 1 + 1 / ((i * δ : ℕ) : ℝ) := by positivity
    have hupp : Real.log (1 + 1 / ((i * δ : ℕ) : ℝ)) ≤ 1 / ((i * δ : ℕ) : ℝ) := by
      simpa using Real.log_le_sub_one_of_pos hpos
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hlow : 1 / (2 * ((i * δ : ℕ) : ℝ)) ≤ 1 - (1 + 1 / ((i * δ : ℕ) : ℝ))⁻¹ := by
      have heq : 1 - (1 + 1 / ((i * δ : ℕ) : ℝ))⁻¹ = 1 / (((i * δ : ℕ) : ℝ) + 1) := by
        have hne : ((i * δ : ℕ) : ℝ) ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [heq, one_div_le_one_div (by positivity) (by positivity)]; linarith
    exact ⟨hlow.trans (by linarith), hupp⟩
  have hharm : ∑ i ∈ Finset.Icc 1 (δ + 1), (1 / ((i * δ : ℕ) : ℝ)) =
      (harmonic (δ + 1) : ℝ) / (δ : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Rat.cast_inv, Rat.cast_natCast]; push_cast; ring
  have hharm2 : ∑ i ∈ Finset.Icc 1 (δ + 1), (1 / (2 * ((i * δ : ℕ) : ℝ))) =
      (harmonic (δ + 1) : ℝ) / (2 * (δ : ℝ)) := by
    rw [show (harmonic (δ + 1) : ℝ) / (2 * (δ : ℝ)) =
      ((harmonic (δ + 1) : ℝ) / (δ : ℝ)) / 2 by ring, ← hharm, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact ⟨hP_pos, hharm2 ▸ hu_eq ▸ Finset.sum_le_sum fun i hi ↦ (hlog_step i hi).1,
    hharm ▸ hu_eq ▸ Finset.sum_le_sum fun i hi ↦ (hlog_step i hi).2⟩

/-- The CSSF factor satisfies $c_{\mathrm{CSSF}}(\delta) = \Theta(\ln \delta / \delta)$ as
$\delta \to \infty$. -/
theorem cssfFactor_isTheta :
    Asymptotics.IsTheta Filter.atTop
      (fun δ : ℕ ↦ cssfFactor δ) (fun δ : ℕ ↦ Real.log (δ : ℝ) / (δ : ℝ)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 3 ?_, Asymptotics.IsBigO.of_bound 6 ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 3] with δ hδ
    have hδpos : (0 : ℝ) < δ := Nat.cast_pos.mpr (by omega)
    obtain ⟨hP_pos, _, hu_upp⟩ := cssf_log_bounds (δ := δ) (by omega)
    let P := ∏ i ∈ Finset.Icc 1 (δ + 1), ((i * δ : ℕ) : ℝ) / ((i * δ + 1 : ℕ) : ℝ)
    have hle_u : cssfFactor δ ≤ -Real.log P := by
      have h1 := Real.add_one_le_exp (Real.log P)
      rw [Real.exp_log hP_pos] at h1
      rw [cssfFactor_def]; linarith
    have hlog3 : 1 ≤ Real.log (δ : ℝ) :=
      (Real.le_log_iff_exp_le hδpos).mpr (Real.exp_one_lt_three.le.trans (by exact_mod_cast hδ))
    have hlog_sq : Real.log ((δ : ℝ) + 1) ≤ 2 * Real.log (δ : ℝ) := by
      have hsq : (δ : ℝ) + 1 ≤ (δ : ℝ) ^ 2 := by
        have : δ + 1 ≤ δ * δ := by nlinarith
        simpa [sq] using (Nat.cast_le (α := ℝ)).mpr this
      exact (Real.log_le_log (by positivity) hsq).trans_eq (Real.log_pow _ 2)
    have hharm_le : (harmonic (δ + 1) : ℝ) ≤ 3 * Real.log (δ : ℝ) := by
      have hh := harmonic_le_one_add_log (δ + 1); push_cast at hh; linarith
    have hbound : cssfFactor δ ≤ 3 * (Real.log (δ : ℝ) / (δ : ℝ)) := by
      have h2 := div_le_div_of_nonneg_right hharm_le hδpos.le
      linarith [show (3 * Real.log (δ : ℝ)) / (δ : ℝ) = 3 * (Real.log (δ : ℝ) / (δ : ℝ)) by ring]
    rw [Real.norm_of_nonneg (cssfFactor_nonneg δ),
      Real.norm_of_nonneg (div_nonneg (Real.log_natCast_nonneg δ) hδpos.le)]; exact hbound
  · filter_upwards [Filter.eventually_ge_atTop 1] with δ hδ
    have hδpos : (0 : ℝ) < δ := Nat.cast_pos.mpr hδ
    obtain ⟨hP_pos, hu_low, hu_upp⟩ := cssf_log_bounds hδ
    let P := ∏ i ∈ Finset.Icc 1 (δ + 1), ((i * δ : ℕ) : ℝ) / ((i * δ + 1 : ℕ) : ℝ)
    let u := -Real.log P
    have hu_le2 : u ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (δ : ℝ) + 1)
      have hh := harmonic_le_one_add_log (δ + 1); push_cast at hh
      have h1 := div_le_div_of_nonneg_right (by linarith : (harmonic (δ + 1) : ℝ) ≤ 1 + δ) hδpos.le
      have h2 : (1 + (δ : ℝ)) / (δ : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hδpos]; have h1d : (1 : ℝ) ≤ δ := Nat.one_le_cast.mpr hδ; linarith
      exact hu_upp.trans (h1.trans h2)
    have hharm_low : Real.log (δ : ℝ) ≤ (harmonic (δ + 1) : ℝ) :=
      (Real.log_le_log hδpos (by exact_mod_cast (by omega : δ ≤ δ + 1 + 1))).trans
        (log_add_one_le_harmonic (δ + 1))
    have hu_nonneg : 0 ≤ u := (div_nonneg (Real.log_natCast_nonneg δ) (by positivity)).trans
      ((div_le_div_of_nonneg_right hharm_low (by positivity)).trans hu_low)
    have hcssf_eq : cssfFactor δ = 1 - (Real.exp u)⁻¹ := by
      rw [cssfFactor_def, ← Real.exp_neg, show -u = Real.log P by dsimp [u]; ring,
        Real.exp_log hP_pos]
    have hinv_le : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
    have hcssf_low : u / 3 ≤ cssfFactor δ := by
      have h1 : u / (1 + u) = 1 - (1 + u)⁻¹ := by
        have hne : (1 + u) ≠ 0 := by linarith
        field_simp [hne]; ring
      have h2 : u / 3 ≤ u / (1 + u) :=
        div_le_div_of_nonneg_left hu_nonneg (by positivity) (by linarith : 1 + u ≤ 3)
      linarith
    have h1 := (div_le_div_of_nonneg_right hharm_low (by positivity)).trans hu_low
    have hfinal : Real.log (δ : ℝ) / (δ : ℝ) ≤ 6 * cssfFactor δ := by
      have h2 : Real.log (δ : ℝ) / (δ : ℝ) = 2 * (Real.log (δ : ℝ) / (2 * (δ : ℝ))) := by ring
      linarith
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_natCast_nonneg δ) hδpos.le),
      Real.norm_of_nonneg (cssfFactor_nonneg δ)]; exact hfinal

private noncomputable def cssfT (δ : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 => (((m + 1 : ℕ) * δ : ℝ) / (((m + 2 : ℕ) * δ + 1 : ℕ) : ℝ)) * cssfT δ (m + 1)

private lemma cssfT_succ {δ m : ℕ} (hm : 1 ≤ m) :
    cssfT δ (m + 1) = (((m : ℝ) * (δ : ℝ)) / (((m + 1 : ℕ) * δ + 1 : ℕ) : ℝ)) * cssfT δ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  simp only [cssfT]

private lemma cssfT_nonneg (δ m : ℕ) : 0 ≤ cssfT δ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [cssfT]
    · simp [cssfT]
    · rw [cssfT]; exact mul_nonneg (by positivity) (ih _ (by omega))

private noncomputable def cssfY (δ m : ℕ) : ℝ :=
  if m ≤ δ then cssfT δ m / (((m + 1 : ℕ) * δ + 1 : ℕ) : ℝ) else cssfT δ (δ + 1)

private lemma cssfY_nonneg (δ m : ℕ) : 0 ≤ cssfY δ m := by
  dsimp only [cssfY]; split_ifs
  · exact div_nonneg (cssfT_nonneg δ m) (by positivity)
  · exact cssfT_nonneg δ (δ + 1)

private lemma cssfT_succ_eq_mul_cssfY {δ m : ℕ} (hm1 : 1 ≤ m) (hmδ : m ≤ δ) :
    cssfT δ (m + 1) = (m : ℝ) * (δ : ℝ) * cssfY δ m := by
  simp only [cssfY, hmδ, ↓reduceIte, cssfT_succ hm1]; ring

private lemma cssfT_sub_succ_eq {δ m : ℕ} (hm1 : 1 ≤ m) (hmδ : m ≤ δ) :
    cssfT δ m - cssfT δ (m + 1) = ((δ + 1 : ℕ) : ℝ) * cssfY δ m := by
  rw [cssfT_succ_eq_mul_cssfY hm1 hmδ]
  simp only [cssfY, hmδ, ↓reduceIte]
  have hden : (((m + 1 : ℕ) * δ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hden]; push_cast; ring

private lemma sum_Icc_sub (f : ℕ → ℝ) : ∀ a b : ℕ, a ≤ b + 1 →
    ∑ j ∈ Finset.Icc a b, (f (j + 1) - f j) = f (b + 1) - f a
  | a, 0, h => by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;> simp
  | a, b + 1, h => by
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [← show b + 2 = a by omega]; simp
    · have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), sum_Icc_sub f a b (by omega)]; ring

private lemma cssf_tail_sum {δ m : ℕ} (hm1 : 1 ≤ m) (hmδ : m ≤ δ + 1) :
    ∑ t ∈ Finset.Icc m δ, ((δ + 1 : ℕ) : ℝ) * cssfY δ t + cssfY δ (δ + 1) = cssfT δ m := by
  have hcon : ∑ t ∈ Finset.Icc m δ, ((δ + 1 : ℕ) : ℝ) * cssfY δ t =
      ∑ t ∈ Finset.Icc m δ, ((-cssfT δ (t + 1)) - (-cssfT δ t)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨htm, htδ⟩ := Finset.mem_Icc.mp ht
    rw [← cssfT_sub_succ_eq (hm1.trans htm) htδ]; ring
  have hy : cssfY δ (δ + 1) = cssfT δ (δ + 1) := by simp [cssfY]
  rw [hcon, sum_Icc_sub (fun t ↦ -cssfT δ t) m δ hmδ, hy]; ring

private lemma cssf_coeff_const {δ m : ℕ} (hm1 : 1 ≤ m) (hmδ : m ≤ δ + 1) :
    ∑ t ∈ Finset.Icc 1 (m - 1), (t : ℝ) * cssfY δ t + (m : ℝ) * cssfT δ m = 1 := by
  induction m, hm1 using Nat.le_induction with
  | base => simp [cssfT]
  | succ k hk ih =>
    have hkδ : k ≤ δ := by omega
    have hih := ih (by omega)
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have h1 := cssfT_succ_eq_mul_cssfY hk hkδ
    have h2 := cssfT_sub_succ_eq hk hkδ
    have hT : cssfT δ k = cssfT δ (k + 1) + ((δ + 1 : ℕ) : ℝ) * cssfY δ k := by linarith
    have hstep : (k : ℝ) * cssfY δ k + ((k + 1 : ℕ) : ℝ) * cssfT δ (k + 1) =
        (k : ℝ) * cssfT δ k := by rw [hT, h1]; push_cast; ring
    linarith

private lemma cssf_rhs_eq {δ : ℕ} (hδ : 1 ≤ δ) :
    ∑ t ∈ Finset.Icc 1 δ, (t : ℝ) * cssfY δ t + cssfY δ (δ + 1) = cssfFactor δ := by
  have hδpos : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrec : ∑ j ∈ Finset.Icc 1 δ, (-cssfT δ (j + 1)) =
      ∑ j ∈ Finset.Icc 1 δ,
        (((j + 1 : ℕ) : ℝ) * (δ : ℝ) * cssfT δ (j + 1) - (j : ℝ) * (δ : ℝ) * cssfT δ j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hT := cssfT_succ (δ := δ) (Finset.mem_Icc.mp hj).1
    have hden : (((j + 1 : ℕ) * δ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcross : (((j + 1 : ℕ) * δ + 1 : ℕ) : ℝ) * cssfT δ (j + 1) =
        (j : ℝ) * (δ : ℝ) * cssfT δ j := by rw [hT]; field_simp [hden]
    push_cast at hcross ⊢; linarith
  have hsumT : ∑ j ∈ Finset.Icc 1 δ, cssfT δ (j + 1) =
      (δ : ℝ) - ((δ + 1 : ℕ) : ℝ) * (δ : ℝ) * cssfT δ (δ + 1) := by
    have htele := sum_Icc_sub (fun m ↦ (m : ℝ) * (δ : ℝ) * cssfT δ m) 1 δ (by omega)
    rw [← hrec, Finset.sum_neg_distrib] at htele
    simp only [Nat.cast_one, one_mul, cssfT, mul_one] at htele; linarith
  have hprod : ∀ j : ℕ, 1 ≤ j →
      ∏ i ∈ Finset.Icc 1 j, ((i * δ : ℕ) : ℝ) / ((i * δ + 1 : ℕ) : ℝ) =
        ((j : ℝ) * (δ : ℝ) / ((δ + 1 : ℕ) : ℝ)) * cssfT δ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp [cssfT]
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ih, cssfT_succ hk]; push_cast; ring
  have hP_eq : ∏ i ∈ Finset.Icc 1 (δ + 1), ((i * δ : ℕ) : ℝ) / ((i * δ + 1 : ℕ) : ℝ) =
      (δ : ℝ) * cssfT δ (δ + 1) := by
    rw [hprod (δ + 1) (by omega)]; have hne : ((δ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hsum_y : ∑ t ∈ Finset.Icc 1 δ, (t : ℝ) * cssfY δ t =
      (1 / (δ : ℝ)) * ∑ t ∈ Finset.Icc 1 δ, cssfT δ (t + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht1, htδ⟩ := Finset.mem_Icc.mp ht
    rw [cssfT_succ_eq_mul_cssfY ht1 htδ]; field_simp [hδpos]
  rw [hsum_y, hsumT, show cssfY δ (δ + 1) = cssfT δ (δ + 1) by simp [cssfY], cssfFactor_def, hP_eq]
  push_cast; field_simp [hδpos]; ring

private lemma fin_downward_closed_mem_iff {L : ℕ} (A : Finset (Fin L))
    (hdown : ∀ ⦃k₁ k₂ : Fin L⦄, k₂ ∈ A → k₁ ≤ k₂ → k₁ ∈ A) (k : Fin L) :
    k ∈ A ↔ k.1 < A.card := by
  constructor
  · intro hk
    have hsub : (Finset.univ.filter fun j : Fin L ↦ j ≤ k) ⊆ A :=
      fun j hj ↦ hdown hk (Finset.mem_filter.mp hj).2
    have hcard : (Finset.univ.filter fun j : Fin L ↦ j ≤ k).card = k.1 + 1 := by
      have heq : (Finset.univ.filter fun j : Fin L ↦ j ≤ k) =
          (Finset.range (k.1 + 1)).attachFin (fun m hm ↦
            lt_of_lt_of_le (Finset.mem_range.mp hm) k.2) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
          Finset.mem_range, Fin.le_def, Nat.lt_succ_iff]
      rw [heq, Finset.card_attachFin, Finset.card_range]
    have hle := hcard ▸ Finset.card_le_card hsub; omega
  · intro hklt; by_contra hnot
    have hsub : A ⊆ Finset.univ.filter fun j : Fin L ↦ j.1 < k.1 := fun j hj ↦
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, by by_contra hle; exact hnot (hdown hj (not_lt.mp hle))⟩
    have hcard : (Finset.univ.filter fun j : Fin L ↦ j.1 < k.1).card = k.1 := by
      have heq : (Finset.univ.filter fun j : Fin L ↦ j.1 < k.1) =
          (Finset.range k.1).attachFin (fun m hm ↦ (Finset.mem_range.mp hm).trans k.2) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
          Finset.mem_range]
      rw [heq, Finset.card_attachFin, Finset.card_range]
    have hle := (Finset.card_le_card hsub).trans_eq hcard; omega

private lemma cssf_step_inequality {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht1 : 1 ≤ t) (htδ : t ≤ G.minDegree) :
    let L := G.greedyDominationSeq.length
    let A := (Finset.univ : Finset (Fin L)).filter fun k ↦ t + 1 ≤ (G.greedyFootprint k).card
    let W := ((Finset.univ : Finset (Fin L)).filter
      fun k ↦ (G.greedyFootprint k).card ≤ t).biUnion G.greedyFootprint
    (G.minDegree + 1) * W.card + t * A.card ≤ t * Fintype.card V := by
  classical
  intro L A W
  have hA_iff := fin_downward_closed_mem_iff A (fun k₁ k₂ hk₂ hk₁₂ ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk₂ ⊢
    exact hk₂.trans (G.card_greedyFootprint_antitone hk₁₂))
  have hk₀_le : A.card ≤ L := (Finset.card_le_univ A).trans_eq (Fintype.card_fin L)
  have hW_eq : W = Finset.univ \ G.greedyDomBefore A.card := by
    ext v
    obtain ⟨kv, _, hkv⟩ := Finset.mem_biUnion.mp (by
      rw [G.biUnion_greedyFootprint_eq_univ]; exact Finset.mem_univ v)
    obtain ⟨hkv_in, hkv_not⟩ := Finset.mem_sdiff.mp ((G.greedyFootprint_eq_sdiff kv) ▸ hkv)
    have hnot_bef : v ∉ G.greedyDomBefore A.card ↔ A.card ≤ kv.1 :=
      ⟨fun hnot ↦ by by_contra hlt; exact hnot (G.greedyDomBefore_mono (not_le.mp hlt) hkv_in),
       fun hle hmem ↦ hkv_not (G.greedyDomBefore_mono hle hmem)⟩
    simp only [W, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    refine ⟨?_, fun hnot ↦ ⟨kv, ?_, hkv⟩⟩
    · rintro ⟨k, hk_le, hvk⟩
      have hkkv : k = kv := by
        by_contra hne; exact (Finset.disjoint_left.mp (G.disjoint_greedyFootprint hne)) hvk hkv
      subst hkkv; rw [hnot_bef]
      by_contra hlt
      have hkA := (hA_iff k).mpr (not_le.mp hlt)
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA; omega
    · have hge := hnot_bef.mp hnot; by_contra hgt
      have hlt_k₀ := (hA_iff kv).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ kv, by omega⟩); omega
  rcases Nat.eq_or_lt_of_le hk₀_le with hk₀_eq | hk₀_lt
  · have hW_empty : W = ∅ := by rw [hW_eq, hk₀_eq, G.greedyDomBefore_length, Finset.sdiff_self]
    have hcard_ge : (t + 1) * A.card ≤ Fintype.card V := by
      rw [← G.sum_card_greedyFootprint_eq_card]
      calc (t + 1) * A.card = ∑ _ : Fin L, (t + 1) := by simp [hk₀_eq, Finset.sum_const, mul_comm]
        _ ≤ ∑ k : Fin L, (G.greedyFootprint k).card := Finset.sum_le_sum fun k _ ↦
            (Finset.mem_filter.mp ((hA_iff k).mpr (by rw [hk₀_eq]; exact k.2))).2
    rw [hW_empty, Finset.card_empty, mul_zero, zero_add]
    exact (Nat.mul_le_mul_right A.card (Nat.le_succ t)).trans
      (hcard_ge.trans (Nat.le_mul_of_pos_left _ ht1))
  · let k0 : Fin L := ⟨A.card, hk₀_lt⟩
    have hk0_le_t : (G.greedyFootprint k0).card ≤ t := by
      by_contra hgt
      exact Nat.lt_irrefl A.card
        ((hA_iff k0).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ k0, by omega⟩))
    have hw_inter_le : ∀ w : V, (G.closedNeighborFinset w ∩ W).card ≤ t := fun w ↦ by
      rw [hW_eq, show G.closedNeighborFinset w ∩ (Finset.univ \ G.greedyDomBefore A.card) =
        G.closedNeighborFinset w \ G.greedyDomBefore A.card from by ext x; simp]
      exact (G.card_sdiff_greedyDomBefore_le_card_greedyFootprint k0 w).trans hk0_le_t
    let S₀ : Finset V := (Finset.univ : Finset (Fin A.card)).image
      fun i ↦ G.greedyDominationSeq[i.1]'(i.2.trans hk₀_lt)
    have hS₀_card : S₀.card = A.card := by
      dsimp only [S₀]; rw [Finset.card_image_of_injective _ fun _ _ heq ↦ Fin.ext
        (G.greedyDominationSeq_nodup.getElem_inj_iff.mp heq), Finset.card_univ, Fintype.card_fin]
    have hS₀_sub : S₀ ⊆ Finset.univ \ W := fun s hs ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      have h1 : G.greedyDominationSeq[i.1] ∈ G.greedyDomBefore (i.1 + 1) := by
        rw [G.greedyDomBefore_succ (i.2.trans hk₀_lt)]
        exact Finset.mem_union_right _ (G.self_mem_closedNeighborFinset _)
      rw [hW_eq]; simp [G.greedyDomBefore_mono i.2 h1]
    have hS₀_no_adj : ∀ s ∈ S₀, ∀ u ∈ W, ¬ G.Adj s u := fun s hs u hu hadj ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      have h1 : u ∈ G.greedyDomBefore (i.1 + 1) := by
        rw [G.greedyDomBefore_succ (i.2.trans hk₀_lt)]
        exact Finset.mem_union_right _ ((G.mem_closedNeighborFinset _ _).mpr (Or.inr hadj))
      rw [hW_eq] at hu; exact (Finset.mem_sdiff.mp hu).2 (G.greedyDomBefore_mono i.2 h1)
    let T := (Finset.univ \ W) \ S₀
    have hT_card : T.card = Fintype.card V - W.card - A.card := by
      dsimp only [T]; rw [Finset.card_sdiff_of_subset hS₀_sub, hS₀_card,
        Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ]
    have hdouble : ∑ u ∈ W, (T.filter fun w ↦ G.Adj u w).card =
        ∑ w ∈ T, (W.filter fun u ↦ G.Adj u w).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hleft : (G.minDegree + 1 - t) * W.card ≤ ∑ u ∈ W, (T.filter fun w ↦ G.Adj u w).card := by
      have hterm : ∀ u ∈ W, G.minDegree + 1 - t ≤ (T.filter fun w ↦ G.Adj u w).card := by
        intro u hu
        have hu_int : (G.neighborFinset u ∩ W).card + 1 ≤ t := by
          have heq : insert u (G.neighborFinset u ∩ W) = G.closedNeighborFinset u ∩ W := by
            ext x; simp only [Finset.mem_insert, Finset.mem_inter, mem_neighborFinset,
              mem_closedNeighborFinset]
            exact ⟨by rintro (rfl | ⟨h, hw⟩) <;> tauto, by rintro ⟨rfl | h, hw⟩ <;> tauto⟩
          have hnot : u ∉ G.neighborFinset u ∩ W := by
            rw [Finset.mem_inter, mem_neighborFinset]; exact fun h ↦ G.loopless.irrefl u h.1
          rw [← Finset.card_insert_of_notMem hnot, heq]; exact hw_inter_le u
        have hdeg_split :
            (G.neighborFinset u ∩ W).card + (G.neighborFinset u \ W).card = G.degree u := by
          rw [Finset.card_inter_add_card_sdiff, card_neighborFinset_eq_degree]
        have hsub_eq : G.neighborFinset u \ W = T.filter (fun w ↦ G.Adj u w) := by
          ext w; simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter, T,
            Finset.mem_univ, true_and]
          exact ⟨fun ⟨hadj, hwW⟩ ↦ ⟨⟨hwW, fun hwS ↦ hS₀_no_adj w hwS u hu hadj.symm⟩, hadj⟩,
            fun ⟨⟨hwW, _⟩, hadj⟩ ↦ ⟨hadj, hwW⟩⟩
        rw [← hsub_eq]; have hmin := G.minDegree_le_degree u; omega
      calc (G.minDegree + 1 - t) * W.card = ∑ _ ∈ W, (G.minDegree + 1 - t) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ W, (T.filter fun w ↦ G.Adj u w).card := Finset.sum_le_sum hterm
    have hright : ∑ w ∈ T, (W.filter fun u ↦ G.Adj u w).card ≤ t * T.card := by
      have hterm : ∀ w ∈ T, (W.filter fun u ↦ G.Adj u w).card ≤ t := fun w _ ↦
        (Finset.card_le_card fun u hu ↦ Finset.mem_inter.mpr
          ⟨(G.mem_closedNeighborFinset _ _).mpr (Or.inr (Finset.mem_filter.mp hu).2.symm),
            (Finset.mem_filter.mp hu).1⟩).trans (hw_inter_le w)
      calc ∑ w ∈ T, (W.filter fun u ↦ G.Adj u w).card ≤ ∑ _ ∈ T, t := Finset.sum_le_sum hterm
        _ = t * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcomb := hleft.trans (hdouble ▸ hright.trans_eq (by rw [hT_card]))
    have hsum_le : W.card + A.card ≤ Fintype.card V := by
      have h1 : W.card + (Finset.univ \ W).card = Fintype.card V := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ]
        exact Nat.add_sub_cancel' (Finset.card_le_univ W)
      have h2 := hS₀_card ▸ Finset.card_le_card hS₀_sub; omega
    have hle' : ((G.minDegree + 1 - t : ℕ) : ℤ) * W.card ≤
        (t : ℤ) * ((Fintype.card V - W.card - A.card : ℕ) : ℤ) := by exact_mod_cast hcomb
    have hc1 : ((G.minDegree + 1 - t : ℕ) : ℤ) = (G.minDegree : ℤ) + 1 - t := by omega
    have hc2 : ((Fintype.card V - W.card - A.card : ℕ) : ℤ) =
        (Fintype.card V : ℤ) - W.card - A.card := by omega
    rw [hc1, hc2] at hle'
    exact_mod_cast (show ((G.minDegree : ℤ) + 1) * W.card + (t : ℤ) * A.card ≤
      (t : ℤ) * Fintype.card V by linarith)

/-- **Clark–Shekhtman–Suen–Fisher (CSSF) bound**: for every finite simple graph `G` with a vertex
linear order, $\gamma_g(G) \le |V|\,c_{\mathrm{CSSF}}(\delta(G))$. -/
theorem greedyDominationNumber_le_cssfBound {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.greedyDominationNumber : ℝ) ≤ (Fintype.card V : ℝ) * cssfFactor G.minDegree := by
  classical
  let δ := G.minDegree
  by_cases hδ0 : δ = 0
  · rw [show G.minDegree = 0 from hδ0, cssfFactor_zero, mul_one]
    exact Nat.cast_le.mpr G.greedyDominationNumber_le_card
  have hδ : 1 ≤ δ := Nat.pos_of_ne_zero hδ0
  let L := G.greedyDominationSeq.length
  let m : Fin L → ℕ := fun k ↦ min (G.greedyFootprint k).card (δ + 1)
  have hm_bounds : ∀ k : Fin L, 1 ≤ m k ∧ m k ≤ δ + 1 := fun k ↦
    ⟨le_min (G.one_le_card_greedyFootprint k) (by omega), min_le_right _ _⟩
  have hineq : ∀ t ∈ Finset.Icc 1 δ,
      ∑ k : Fin L, (if m k ≤ t then (m k : ℝ) * ((δ + 1 : ℕ) : ℝ) else (t : ℝ)) ≤
        (t : ℝ) * Fintype.card V := by
    intro t ht; obtain ⟨ht1, htδ⟩ := Finset.mem_Icc.mp ht
    have hnat := cssf_step_inequality G ht1 htδ
    dsimp only at hnat
    have hfilt : (Finset.univ : Finset (Fin L)).filter (fun k ↦ (G.greedyFootprint k).card ≤ t) =
        (Finset.univ : Finset (Fin L)).filter (fun k ↦ m k ≤ t) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, m, min_le_iff]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd h' (by omega)⟩
    have hW : (((Finset.univ : Finset (Fin L)).filter
        fun k ↦ (G.greedyFootprint k).card ≤ t).biUnion G.greedyFootprint).card =
        ∑ k : Fin L, if m k ≤ t then m k else 0 := by
      rw [Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ G.disjoint_greedyFootprint hne),
        ← Finset.sum_filter, hfilt]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : m k ≤ t := (Finset.mem_filter.mp hk).2
      have hmin : (G.greedyFootprint k).card = m k :=
        (Nat.min_eq_left (by simp only [m, min_le_iff] at hk_le; omega)).symm
      rw [hmin]
    have hA : ((Finset.univ : Finset (Fin L)).filter
        fun k ↦ t + 1 ≤ (G.greedyFootprint k).card).card =
        ∑ k : Fin L, if t < m k then 1 else 0 := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heq : t + 1 ≤ (G.greedyFootprint k).card ↔ t < m k := by
        simp only [m, lt_min_iff]; omega
      simp_rw [heq]
    rw [hW, hA] at hnat
    have hreal : ((δ + 1 : ℕ) : ℝ) * (∑ k : Fin L, if m k ≤ t then (m k : ℝ) else 0) +
        (t : ℝ) * (∑ k : Fin L, if t < m k then (1 : ℝ) else 0) ≤
        (t : ℝ) * Fintype.card V := by
      have hcast : ((δ + 1 : ℕ) : ℝ) * ((∑ k : Fin L, if m k ≤ t then m k else 0 : ℕ) : ℝ) +
          (t : ℝ) * ((∑ k : Fin L, if t < m k then 1 else 0 : ℕ) : ℝ) ≤
          (t : ℝ) * Fintype.card V := by exact_mod_cast hnat
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one] using hcast
    refine le_trans (le_of_eq ?_) hreal
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hmk : m k ≤ t
    · have hnt : ¬ t < m k := not_lt.mpr hmk
      simp only [hmk, ↓reduceIte, hnt]; ring
    · have hlt : t < m k := lt_of_not_ge hmk
      simp only [hmk, ↓reduceIte, hlt]; ring
  have hpart : ∑ k : Fin L, (m k : ℝ) ≤ Fintype.card V := by
    have hnat : ∑ k : Fin L, m k ≤ Fintype.card V :=
      (Finset.sum_le_sum fun k _ ↦ min_le_left _ _).trans_eq G.sum_card_greedyFootprint_eq_card
    exact_mod_cast hnat
  have hweighted := calc
      ∑ k : Fin L,
        (∑ t ∈ Finset.Icc 1 δ, cssfY δ t *
          (if m k ≤ t then (m k : ℝ) * ((δ + 1 : ℕ) : ℝ) else (t : ℝ)) +
          cssfY δ (δ + 1) * (m k : ℝ))
        = ∑ t ∈ Finset.Icc 1 δ, cssfY δ t *
            ∑ k : Fin L, (if m k ≤ t then (m k : ℝ) * ((δ + 1 : ℕ) : ℝ) else (t : ℝ)) +
            cssfY δ (δ + 1) * ∑ k : Fin L, (m k : ℝ) := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ t ∈ Finset.Icc 1 δ, cssfY δ t * ((t : ℝ) * Fintype.card V) +
            cssfY δ (δ + 1) * Fintype.card V :=
          add_le_add
            (Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hineq t ht) (cssfY_nonneg δ t))
            (mul_le_mul_of_nonneg_left hpart (cssfY_nonneg δ (δ + 1)))
      _ = (∑ t ∈ Finset.Icc 1 δ, (t : ℝ) * cssfY δ t + cssfY δ (δ + 1)) * Fintype.card V := by
          rw [add_mul, Finset.sum_mul]
          exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = cssfFactor δ * Fintype.card V := by rw [cssf_rhs_eq hδ]
  have hterm : ∀ k : Fin L,
      ∑ t ∈ Finset.Icc 1 δ, cssfY δ t *
        (if m k ≤ t then (m k : ℝ) * ((δ + 1 : ℕ) : ℝ) else (t : ℝ)) +
        cssfY δ (δ + 1) * (m k : ℝ) = 1 := by
    intro k; obtain ⟨hm1, hmδ⟩ := hm_bounds k
    have hf1 : (Finset.Icc 1 δ).filter (fun t ↦ m k ≤ t) = Finset.Icc (m k) δ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hf2 : (Finset.Icc 1 δ).filter (fun t ↦ ¬ m k ≤ t) = Finset.Icc 1 (m k - 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hsplit : ∑ t ∈ Finset.Icc 1 δ, cssfY δ t *
          (if m k ≤ t then (m k : ℝ) * ((δ + 1 : ℕ) : ℝ) else (t : ℝ)) =
        ∑ t ∈ Finset.Icc 1 (m k - 1), (t : ℝ) * cssfY δ t +
        (m k : ℝ) * ∑ t ∈ Finset.Icc (m k) δ, ((δ + 1 : ℕ) : ℝ) * cssfY δ t := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 δ) (fun t ↦ m k ≤ t),
        hf1, hf2, add_comm, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hnot : ¬ m k ≤ t := by have := (Finset.mem_Icc.mp ht).2; omega
        simp only [hnot, ↓reduceIte]; ring
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hle : m k ≤ t := (Finset.mem_Icc.mp ht).1
        simp only [hle, ↓reduceIte]; ring
    rw [hsplit]
    calc _ = ∑ t ∈ Finset.Icc 1 (m k - 1), (t : ℝ) * cssfY δ t +
          (m k : ℝ) * (∑ t ∈ Finset.Icc (m k) δ, ((δ + 1 : ℕ) : ℝ) * cssfY δ t +
            cssfY δ (δ + 1)) := by ring
      _ = ∑ t ∈ Finset.Icc 1 (m k - 1), (t : ℝ) * cssfY δ t + (m k : ℝ) * cssfT δ (m k) := by
          rw [cssf_tail_sum hm1 hmδ]
      _ = 1 := cssf_coeff_const hm1 hmδ
  have hlhs : ∑ k : Fin L,
      (∑ t ∈ Finset.Icc 1 δ, cssfY δ t *
        (if m k ≤ t then (m k : ℝ) * ((δ + 1 : ℕ) : ℝ) else (t : ℝ)) +
        cssfY δ (δ + 1) * (m k : ℝ)) = (G.greedyDominationNumber : ℝ) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, greedyDominationNumber_def]
  rw [hlhs, mul_comm] at hweighted; exact hweighted

end CSSF

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

private lemma greedyStep_fin_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (hU : U ≠ Finset.univ) (v₀ : Fin n)
    (hspec : ∀ w : Fin n,
      (let gw := ((Finset.univ : Finset (Fin n)).filter fun u ↦ (u = w ∨ G.Adj w u) ∧ u ∉ U).card
       let gv := ((Finset.univ : Finset (Fin n)).filter fun u ↦ (u = v₀ ∨ G.Adj v₀ u) ∧ u ∉ U).card
       gw ≤ gv ∧ (gw = gv → v₀ ≤ w))) :
    G.greedyStep U hU = v₀ := by
  have hcard : ∀ w : Fin n, (G.closedNeighborFinset w \ U).card =
      ((Finset.univ : Finset (Fin n)).filter fun u ↦ (u = w ∨ G.Adj w u) ∧ u ∉ U).card :=
    fun w ↦ by congr 1; ext u; simp [mem_closedNeighborFinset]
  refine le_antisymm ?_ ?_
  · refine G.greedyStep_tie_break U hU (le_antisymm (G.greedyStep_max_gain U hU v₀) ?_)
    rw [hcard, hcard]; exact (hspec (G.greedyStep U hU)).1
  · refine (hspec (G.greedyStep U hU)).2 ?_
    rw [← hcard, ← hcard]
    exact le_antisymm (by rw [hcard, hcard]; exact (hspec (G.greedyStep U hU)).1)
      (G.greedyStep_max_gain U hU v₀)

private lemma union_closedNeighborFinset_fin_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (h : ∀ x : Fin n, (x ∈ U ∨ x = v ∨ G.Adj v x) ↔ x ∈ S) :
    U ∪ G.closedNeighborFinset v = S := by
  ext x; simpa only [Finset.mem_union, mem_closedNeighborFinset] using h x

private lemma greedyDominationSeq_two_steps {n : ℕ} (G : SimpleGraph (Fin n))
    {v₀ v₁ : Fin n} {U₁ : Finset (Fin n)} (hne0 : (∅ : Finset (Fin n)) ≠ Finset.univ)
    (h1 : G.greedyStep ∅ hne0 = v₀)
    (hU1 : (∅ : Finset (Fin n)) ∪ G.closedNeighborFinset v₀ = U₁)
    (hne1 : U₁ ≠ Finset.univ) (h2 : G.greedyStep U₁ hne1 = v₁)
    (hU2 : U₁ ∪ G.closedNeighborFinset v₁ = Finset.univ) : G.greedyDominationNumber = 2 := by
  have hseq : G.greedyDominationSeq = [v₀, v₁] := by
    rw [greedyDominationSeq_def, G.greedyDominationListFrom_eq_cons_of_ne_univ hne0,
      h1, hU1, G.greedyDominationListFrom_eq_cons_of_ne_univ hne1, h2, hU2,
      greedyDominationListFrom_univ]
  rw [greedyDominationNumber_def, hseq]; norm_num

/-- Alternative linear order on `Fin 5` placing the center vertex `2` smallest
(`2 < 1 < 0 < 3 < 4`). -/
@[instance_reducible]
def centerFirstFinFiveOrder : LinearOrder (Fin 5) :=
  LinearOrder.lift' (Equiv.swap (0 : Fin 5) 2) (Equiv.injective _)

lemma centerFirstFinFiveOrder_le_iff (x y : Fin 5) :
    centerFirstFinFiveOrder.le x y ↔
      Equiv.swap (0 : Fin 5) 2 x ≤ Equiv.swap (0 : Fin 5) 2 y := Iff.rfl

private def pathFiveCenterFirst : SimpleGraph (Fin 5) :=
  (pathGraph 5).comap (Equiv.swap (0 : Fin 5) 2)

private instance : DecidableRel pathFiveCenterFirst.Adj := fun a b ↦
  inferInstanceAs (Decidable ((pathGraph 5).Adj (Equiv.swap 0 2 a) (Equiv.swap 0 2 b)))

private def pathFiveCenterFirstIso : pathFiveCenterFirst ≃g pathGraph 5 where
  toEquiv := Equiv.swap (0 : Fin 5) 2
  map_rel_iff' := Iff.rfl

private lemma pathFiveCenterFirstIso_apply (x : Fin 5) :
    pathFiveCenterFirstIso x = Equiv.swap (0 : Fin 5) 2 x := rfl

/-- Domination number of the $5$-vertex path $P_5$ is $2$. -/
theorem dominationNumber_pathGraph_five : (pathGraph 5).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · refine (pathGraph 5).dominationNumber_le_of_isDominatingSet (S := {1, 3})
      (isDominatingSet_iff.mpr fun u ↦ ?_)
    fin_cases u <;> simp [pathGraph_adj]
  · obtain ⟨S, hS, hcard⟩ := (pathGraph 5).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]; by_contra! hlt
    rcases (by omega : S.card = 0 ∨ S.card = 1) with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.coe_empty, isDominatingSet_empty_iff] at hS
      exact hS.false 0
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
      have hbad : ∃ u : Fin 5, u ∉ ({v} : Finset (Fin 5)) ∧ ¬ (pathGraph 5).Adj u v := by
        fin_cases v <;> decide
      obtain ⟨u, hu, hnot⟩ := hbad
      obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hS u).resolve_left hu
      exact hnot ((Finset.mem_singleton.mp hw) ▸ hadj)

/-- Under the standard linear order on `Fin 5`, $\gamma_g(P_5) = 2 = \gamma(P_5)$. -/
theorem greedyDominationNumber_pathGraph_five : (pathGraph 5).greedyDominationNumber = 2 :=
  greedyDominationSeq_two_steps (pathGraph 5) (by decide)
    (greedyStep_fin_eq (pathGraph 5) ∅ (by decide) 1 (by decide))
    (union_closedNeighborFinset_fin_eq _ _ _ _ (by decide)) (by decide)
    (greedyStep_fin_eq (pathGraph 5) {0, 1, 2} (by decide) 3 (by decide))
    (union_closedNeighborFinset_fin_eq _ _ _ _ (by decide))

/-- Under `centerFirstFinFiveOrder` (`2 < 1 < 0 < 3 < 4`), $\gamma_g(P_5) = 3 > 2 = \gamma(P_5)$. -/
theorem greedyDominationNumber_pathGraph_five_centerFirst :
    @greedyDominationNumber (Fin 5) _ centerFirstFinFiveOrder (pathGraph 5) = 3 := by
  have hord : ∀ x y : Fin 5,
      x ≤ y ↔ centerFirstFinFiveOrder.le (pathFiveCenterFirstIso x)
        (pathFiveCenterFirstIso y) := fun x y ↦ by
    rw [centerFirstFinFiveOrder_le_iff, pathFiveCenterFirstIso_apply,
      pathFiveCenterFirstIso_apply]
    simp only [Equiv.swap_apply_self]
  rw [← @Iso.greedyDominationNumber_eq (Fin 5) _ _ (Fin 5) _ centerFirstFinFiveOrder
    pathFiveCenterFirst (pathGraph 5) pathFiveCenterFirstIso hord]
  have h1 := greedyStep_fin_eq pathFiveCenterFirst ∅ (by decide) 0 (by decide)
  have hU1 := union_closedNeighborFinset_fin_eq pathFiveCenterFirst ∅ 0 {0, 1, 3} (by decide)
  have h2 := greedyStep_fin_eq pathFiveCenterFirst {0, 1, 3} (by decide) 1 (by decide)
  have hU2 :=
    union_closedNeighborFinset_fin_eq pathFiveCenterFirst {0, 1, 3} 1 {0, 1, 2, 3} (by decide)
  have h3 := greedyStep_fin_eq pathFiveCenterFirst {0, 1, 2, 3} (by decide) 3 (by decide)
  have hU3 :=
    union_closedNeighborFinset_fin_eq pathFiveCenterFirst {0, 1, 2, 3} 3 Finset.univ (by decide)
  have hseq : pathFiveCenterFirst.greedyDominationSeq = [0, 1, 3] := by
    rw [greedyDominationSeq_def,
      pathFiveCenterFirst.greedyDominationListFrom_eq_cons_of_ne_univ (by decide), h1, hU1,
      pathFiveCenterFirst.greedyDominationListFrom_eq_cons_of_ne_univ (by decide), h2, hU2,
      pathFiveCenterFirst.greedyDominationListFrom_eq_cons_of_ne_univ (by decide), h3, hU3,
      greedyDominationListFrom_univ]
  rw [greedyDominationNumber_def, hseq]; norm_num

/-- Strict separation $\gamma(P_5) = 2 < 3 = \gamma_g(P_5)$ under `centerFirstFinFiveOrder`. -/
theorem dominationNumber_lt_greedyDominationNumber_pathGraph_five_centerFirst :
    (pathGraph 5).dominationNumber <
      @greedyDominationNumber (Fin 5) _ centerFirstFinFiveOrder (pathGraph 5) := by
  rw [dominationNumber_pathGraph_five, greedyDominationNumber_pathGraph_five_centerFirst]; norm_num

/-- Greedy domination number of $K_2$ is $1$. -/
theorem greedyDominationNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).greedyDominationNumber = 1 := greedyDominationNumber_top

/-- Verification of $\gamma_f(K_2) = \gamma(K_2) = \gamma_g(K_2) = 1$ and both upper bounds. -/
theorem domination_bounds_top_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    G.fracDominationNumber = 1 ∧ G.dominationNumber = 1 ∧ G.greedyDominationNumber = 1 ∧
      (G.greedyDominationNumber : ℝ) ≤
        (1 + Real.log (1 + (G.maxDegree : ℝ))) * G.fracDominationNumber ∧
      (G.greedyDominationNumber : ℝ) ≤ (Fintype.card (Fin 2) : ℝ) * cssfFactor G.minDegree :=
  ⟨fracDominationNumber_top_fin_two, dominationNumber_top_fin_two,
    greedyDominationNumber_top_fin_two,
    (⊤ : SimpleGraph (Fin 2)).greedyDominationNumber_le_one_add_log_mul_fracDominationNumber,
    (⊤ : SimpleGraph (Fin 2)).greedyDominationNumber_le_cssfBound⟩

/-- Under the standard linear order on `Fin 5`, $\gamma_g(C_5) = 2$. -/
theorem greedyDominationNumber_cycleGraph_five : (cycleGraph 5).greedyDominationNumber = 2 :=
  greedyDominationSeq_two_steps (cycleGraph 5) (by decide)
    (greedyStep_fin_eq (cycleGraph 5) ∅ (by decide) 0 (by decide))
    (union_closedNeighborFinset_fin_eq _ _ _ _ (by decide)) (by decide)
    (greedyStep_fin_eq (cycleGraph 5) {0, 1, 4} (by decide) 2 (by decide))
    (union_closedNeighborFinset_fin_eq _ _ _ _ (by decide))

/-- Verification of $\gamma_f(C_5) = 5/3 < 2 = \gamma(C_5) = \gamma_g(C_5)$ and both upper
bounds on $C_5$. -/
theorem domination_chain_and_bounds_cycleGraph_five :
    (cycleGraph 5).fracDominationNumber < ((cycleGraph 5).dominationNumber : ℝ) ∧
      ((cycleGraph 5).dominationNumber : ℝ) ≤ ((cycleGraph 5).greedyDominationNumber : ℝ) ∧
      ((cycleGraph 5).greedyDominationNumber : ℝ) ≤
        (1 + Real.log (1 + ((cycleGraph 5).maxDegree : ℝ))) * (cycleGraph 5).fracDominationNumber ∧
      ((cycleGraph 5).greedyDominationNumber : ℝ) ≤
        (Fintype.card (Fin 5) : ℝ) * cssfFactor (cycleGraph 5).minDegree :=
  ⟨fracDominationNumber_lt_dominationNumber_cycleGraph_five,
    Nat.cast_le.mpr (cycleGraph 5).dominationNumber_le_greedyDominationNumber,
    (cycleGraph 5).greedyDominationNumber_le_one_add_log_mul_fracDominationNumber,
    (cycleGraph 5).greedyDominationNumber_le_cssfBound⟩

end Witnesses

end SimpleGraph
