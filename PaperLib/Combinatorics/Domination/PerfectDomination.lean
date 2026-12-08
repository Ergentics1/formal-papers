module

public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.Domination.PerfectCode
public import PaperLib.Combinatorics.SimpleGraph.Irredundance.Basic
public import PaperLib.Combinatorics.SimpleGraph.SuperDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.FinCases

/-!
# Perfect Dominating Sets and Efficient Closed Domination

Reusable combinatorics for perfect dominating sets, the perfect domination number $\gamma_p(G)$,
external private neighborhood partitions of $V \setminus S$, efficient closed domination
(equivalently, perfect codes), and benchmark separations on $C_4$, $C_5$, $C_6$, and $K_{1, 3}$
on `SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- **Perfect dominating sets**: `SimpleGraph.IsPerfectDomination`,
  `SimpleGraph.isPerfectDomination_def`, `SimpleGraph.isPerfectDomination_iff`,
  `SimpleGraph.IsPerfectDomination.isDominatingSet`,
  `SimpleGraph.isPerfectDomination_univ`, `SimpleGraph.isPerfectDomination_empty_iff`,
  `SimpleGraph.Iso.isPerfectDomination_image_iff`,
  `SimpleGraph.Iso.isPerfectDomination_preimage_iff`,
  `SimpleGraph.decidableIsPerfectDominationCoe`,
  `SimpleGraph.isPerfectCode_iff_isPerfectDomination_and_isIndepSet`,
  `SimpleGraph.isPerfectCode_iff_isDominatingSet_and_isTwoPacking`,
  `SimpleGraph.IsPerfectCode.isPerfectDomination`,
  `SimpleGraph.IsPerfectCode.isTwoPacking`.
- **Perfect domination number**: `SimpleGraph.perfectDominationNumber`,
  `SimpleGraph.perfectDominationNumber_def`,
  `SimpleGraph.exists_isPerfectDomination_card_eq_perfectDominationNumber`,
  `SimpleGraph.perfectDominationNumber_le_of_isPerfectDomination`,
  `SimpleGraph.perfectDominationNumber_le_card`,
  `SimpleGraph.dominationNumber_le_perfectDominationNumber`,
  `SimpleGraph.Iso.perfectDominationNumber_eq`,
  `SimpleGraph.perfectDominationNumber_of_isEmpty`,
  `SimpleGraph.one_le_perfectDominationNumber_of_nonempty`,
  `SimpleGraph.perfectDominationNumber_eq_zero_iff`,
  `SimpleGraph.IsPerfectCode.perfectDominationNumber_eq`,
  `SimpleGraph.IsPerfectCode.card_eq_perfectDominationNumber`.
- **External private neighbor finsets and partition**:
  `SimpleGraph.extPrivateFinset`, `SimpleGraph.coe_extPrivateFinset`,
  `SimpleGraph.mem_extPrivateFinset`,
  `SimpleGraph.mem_extPrivateNeighborSet_iff_inter_eq_singleton`,
  `SimpleGraph.extPrivateNeighborSet_nonempty_iff_hasExternalPrivateNeighbor`,
  `SimpleGraph.IsPerfectDomination.existsUnique_mem_extPrivateNeighborSet`,
  `SimpleGraph.IsPerfectDomination.pairwiseDisjoint_extPrivateNeighborSet`,
  `SimpleGraph.IsPerfectDomination.iUnion_extPrivateNeighborSet`,
  `SimpleGraph.IsPerfectDomination.biUnion_extPrivateFinset`,
  `SimpleGraph.IsPerfectDomination.card_eq_add_sum_card_extPrivateFinset`.
- **Efficient closed domination**: `SimpleGraph.IsEfficientClosedDomination`,
  `SimpleGraph.isEfficientClosedDomination_def`, `SimpleGraph.isEfficientClosedDomination_iff`,
  `SimpleGraph.isEfficientClosedDomination_iff_exists_isPerfectCode`,
  `SimpleGraph.Iso.isEfficientClosedDomination_iff`,
  `SimpleGraph.isEfficientClosedDomination_iff_exists_dominationNumber_and_packingNumber`,
  `SimpleGraph.IsEfficientClosedDomination.packingNumber_eq_dominationNumber`,
  `SimpleGraph.IsEfficientClosedDomination.perfectDominationNumber_eq_dominationNumber`,
  `SimpleGraph.isEfficientClosedDomination_of_dominationNumber_eq_one`.
- **Benchmark witnesses**: `SimpleGraph.isPerfectDomination_cycleGraph_six_pair`,
  `SimpleGraph.isEfficientClosedDomination_cycleGraph_six`,
  `SimpleGraph.dominationNumber_cycleGraph_six`,
  `SimpleGraph.perfectDominationNumber_cycleGraph_six`,
  `SimpleGraph.isPerfectDomination_cycleGraph_four_pair`,
  `SimpleGraph.perfectDominationNumber_cycleGraph_four`,
  `SimpleGraph.not_isEfficientClosedDomination_cycleGraph_four`,
  `SimpleGraph.isPerfectDomination_cycleGraph_five_triple`,
  `SimpleGraph.perfectDominationNumber_cycleGraph_five`,
  `SimpleGraph.not_isEfficientClosedDomination_cycleGraph_five`,
  `SimpleGraph.isPerfectCode_starGraph_singleton`,
  `SimpleGraph.perfectDominationNumber_starGraph_four`,
  `SimpleGraph.isEfficientClosedDomination_starGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Perfect Dominating Sets -/

section PerfectDominatingSet

variable {V W : Type*}

/-- A vertex subset `S` is a **perfect dominating set** of `G` if every vertex `v ∉ S` is
adjacent to a unique vertex `u ∈ S`. -/
def IsPerfectDomination (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v ∉ S, ∃! u : V, u ∈ S ∧ G.Adj v u

/-- Definitional expansion of `SimpleGraph.IsPerfectDomination`. -/
lemma isPerfectDomination_def (G : SimpleGraph V) (S : Set V) :
    G.IsPerfectDomination S = (∀ v ∉ S, ∃! u : V, u ∈ S ∧ G.Adj v u) := rfl

/-- Pointwise unique-neighbor characterization of `SimpleGraph.IsPerfectDomination`. -/
@[simp, grind =]
lemma isPerfectDomination_iff (G : SimpleGraph V) (S : Set V) :
    G.IsPerfectDomination S ↔ ∀ v ∉ S, ∃! u : V, u ∈ S ∧ G.Adj v u := Iff.rfl

/-- Every perfect dominating set of `G` is a dominating set of `G`. -/
theorem IsPerfectDomination.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (h : G.IsPerfectDomination S) : G.IsDominatingSet S :=
  isDominatingSet_iff.mpr fun v ↦ by
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · exact Or.inr (h v hv).exists

/-- The full vertex set `Set.univ` is always a perfect dominating set of `G`. -/
lemma isPerfectDomination_univ (G : SimpleGraph V) : G.IsPerfectDomination Set.univ :=
  fun _ hv ↦ absurd (Set.mem_univ _) hv

/-- The empty set is a perfect dominating set of `G` iff the vertex type is empty. -/
lemma isPerfectDomination_empty_iff (G : SimpleGraph V) :
    G.IsPerfectDomination ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ (G.isDominatingSet_empty_iff).mp h.isDominatingSet, fun _ v ↦ isEmptyElim v⟩

/-- Graph isomorphisms preserve and reflect perfect dominating sets under direct images. -/
theorem Iso.isPerfectDomination_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsPerfectDomination (e '' S) ↔ G.IsPerfectDomination S := by
  simp only [isPerfectDomination_iff]
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hev : e v ∉ e '' S := fun ⟨u, hu, hue⟩ ↦ hv (e.injective hue ▸ hu)
    obtain ⟨w, ⟨⟨u, hu, rfl⟩, hadj⟩, huniq⟩ := h (e v) hev
    refine ⟨u, ⟨hu, e.map_adj_iff.mp hadj⟩, fun u' ⟨hu', hadj'⟩ ↦ ?_⟩
    exact e.injective (huniq (e u') ⟨⟨u', hu', rfl⟩, e.map_adj_iff.mpr hadj'⟩)
  · have hew : e.symm w ∉ S := fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩
    obtain ⟨u, ⟨hu, hadj⟩, huniq⟩ := h (e.symm w) hew
    have hadj' : H.Adj w (e u) := by simpa using e.map_adj_iff.mpr hadj
    refine ⟨e u, ⟨⟨u, hu, rfl⟩, hadj'⟩, ?_⟩
    rintro _ ⟨⟨u', hu', rfl⟩, hadj''⟩
    have hadj''' : G.Adj (e.symm w) u' := e.map_adj_iff.mp (by simpa using hadj'')
    exact congrArg e (huniq u' ⟨hu', hadj'''⟩)

/-- Graph isomorphisms preserve and reflect perfect dominating sets under preimages. -/
theorem Iso.isPerfectDomination_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : Set W) : G.IsPerfectDomination (e ⁻¹' T) ↔ H.IsPerfectDomination T := by
  have hpre : e ⁻¹' T = e.symm '' T := Set.ext fun v ↦
    ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  rw [hpre, e.symm.isPerfectDomination_image_iff]

/-- Decidability of perfect domination for a finset in a finite decidable graph. -/
instance decidableIsPerfectDominationCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (G.IsPerfectDomination (S : Set V)) :=
  decidable_of_iff'
    (∀ v : V, v ∉ S → ∃ u ∈ S, G.Adj v u ∧ ∀ u' ∈ S, G.Adj v u' → u' = u)
    (by
      rw [isPerfectDomination_iff]
      refine forall₂_congr fun v _ ↦ ?_
      simp only [ExistsUnique, Finset.mem_coe, and_assoc]
      exact exists_congr fun u ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun h u' hu' hadj ↦ h u' ⟨hu', hadj⟩, fun h u' ⟨hu', hadj⟩ ↦ h u' hu' hadj⟩)

/-- A subset `C` is a perfect code of `G` iff `C` is both a perfect dominating set and an
independent set of `G`. -/
theorem isPerfectCode_iff_isPerfectDomination_and_isIndepSet {G : SimpleGraph V} {C : Set V} :
    G.IsPerfectCode C ↔ G.IsPerfectDomination C ∧ G.IsIndepSet C :=
  and_comm

/-- A subset `C` is a perfect code of `G` iff `C` is both a dominating set and a
closed-neighborhood `2`-packing of `G`. -/
theorem isPerfectCode_iff_isDominatingSet_and_isTwoPacking {G : SimpleGraph V} {C : Set V} :
    G.IsPerfectCode C ↔ G.IsDominatingSet C ∧ G.IsTwoPacking C := by
  refine ⟨fun hC ↦ ⟨hC.isDominatingSet, hC.pairwiseDisjoint_closedNeighborSet⟩, ?_⟩
  rintro ⟨hdom, hpack⟩
  refine ⟨hpack.isIndepSet, fun v hv ↦ ?_⟩
  obtain ⟨c, hc, hadj⟩ := (isDominatingSet_iff.mp hdom v).resolve_left hv
  refine ⟨c, ⟨hc, hadj⟩, fun c' ⟨hc', hadj'⟩ ↦ by_contra fun hne ↦ ?_⟩
  have hdisj := (G.isTwoPacking_iff C).mp hpack hc' hc hne
  exact Set.disjoint_left.mp hdisj
    ((G.mem_closedNeighborSet c' v).mpr (Or.inr hadj'.symm))
    ((G.mem_closedNeighborSet c v).mpr (Or.inr hadj.symm))

/-- Every perfect code of `G` is a perfect dominating set of `G`. -/
theorem IsPerfectCode.isPerfectDomination {G : SimpleGraph V} {C : Set V}
    (h : G.IsPerfectCode C) : G.IsPerfectDomination C :=
  (isPerfectCode_iff_isPerfectDomination_and_isIndepSet.mp h).1

/-- Every perfect code of `G` is a closed-neighborhood `2`-packing of `G`. -/
theorem IsPerfectCode.isTwoPacking {G : SimpleGraph V} {C : Set V} (h : G.IsPerfectCode C) :
    G.IsTwoPacking C :=
  (isPerfectCode_iff_isDominatingSet_and_isTwoPacking.mp h).2

end PerfectDominatingSet

/-! ### 2. Perfect Domination Number -/

section PerfectDominationNumber

variable {V W : Type*}

/-- The **perfect domination number** $\gamma_p(G)$ of a finite graph `G`: the minimum cardinality
of a perfect dominating set in `G`. -/
noncomputable def perfectDominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, G.IsPerfectDomination (S : Set V) ∧ S.card = k}

/-- Unbounded-form characterization of `SimpleGraph.perfectDominationNumber`. -/
lemma perfectDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.perfectDominationNumber =
      sInf {k | ∃ S : Finset V, G.IsPerfectDomination (S : Set V) ∧ S.card = k} := by
  rw [perfectDominationNumber]
  congr 1
  ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a perfect dominating finset achieving $\gamma_p(G)$. -/
theorem exists_isPerfectDomination_card_eq_perfectDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsPerfectDomination (S : Set V) ∧ S.card = G.perfectDominationNumber := by
  rw [perfectDominationNumber_def]
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsPerfectDomination (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

/-- The cardinality of any perfect dominating finset bounds $\gamma_p(G)$ from above. -/
lemma perfectDominationNumber_le_of_isPerfectDomination [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsPerfectDomination (S : Set V)) :
    G.perfectDominationNumber ≤ S.card := by
  rw [perfectDominationNumber_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- The perfect domination number of a finite graph is at most its vertex cardinality. -/
lemma perfectDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.perfectDominationNumber ≤ Fintype.card V :=
  (G.perfectDominationNumber_le_of_isPerfectDomination (S := Finset.univ) (by simp)).trans_eq
    Finset.card_univ

/-- Every finite graph satisfies $\gamma(G) \le \gamma_p(G)$. -/
theorem dominationNumber_le_perfectDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.perfectDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isPerfectDomination_card_eq_perfectDominationNumber
  exact hcard ▸ G.dominationNumber_le_of_isDominatingSet hS.isDominatingSet

/-- Graph isomorphisms preserve the perfect domination number. -/
theorem Iso.perfectDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.perfectDominationNumber = H.perfectDominationNumber := by
  rw [perfectDominationNumber_def, perfectDominationNumber_def]
  congr 1
  ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isPerfectDomination_image_iff (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (e.symm.isPerfectDomination_image_iff (T : Set W)).mpr hT

/-- The perfect domination number of an empty graph is `0`. -/
@[simp]
lemma perfectDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.perfectDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.perfectDominationNumber_le_card.trans_eq Fintype.card_eq_zero)

/-- Every nonempty finite graph has perfect domination number at least `1`. -/
lemma one_le_perfectDominationNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.perfectDominationNumber :=
  G.one_le_dominationNumber_of_nonempty.trans G.dominationNumber_le_perfectDominationNumber

/-- The perfect domination number vanishes iff the vertex type is empty. -/
@[grind =]
lemma perfectDominationNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.perfectDominationNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := G.one_le_perfectDominationNumber_of_nonempty; omega,
    fun _ ↦ G.perfectDominationNumber_of_isEmpty⟩

/-- Every perfect code `C` of a finite graph `G` achieves $\gamma_p(G) = |C|$. -/
theorem IsPerfectCode.perfectDominationNumber_eq [Fintype V] {G : SimpleGraph V} {C : Set V}
    (hC : G.IsPerfectCode C) : G.perfectDominationNumber = Nat.card C := by
  classical
  refine le_antisymm ?_ ?_
  · have hpdom : G.IsPerfectDomination (C.toFinset : Set V) := by
      simpa using hC.isPerfectDomination
    simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using
      G.perfectDominationNumber_le_of_isPerfectDomination hpdom
  · rw [← hC.dominationNumber_eq]
    exact G.dominationNumber_le_perfectDominationNumber

/-- Finset-cardinality specialization of `SimpleGraph.IsPerfectCode.perfectDominationNumber_eq`. -/
theorem IsPerfectCode.card_eq_perfectDominationNumber [Fintype V] {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsPerfectCode (C : Set V)) : C.card = G.perfectDominationNumber := by
  classical
  simpa [Nat.card_eq_fintype_card] using hC.perfectDominationNumber_eq.symm

end PerfectDominationNumber

/-! ### 3. External Private Neighbor Finsets and Partition of `Sᶜ` -/

section ExternalPrivateNeighbors

variable {V : Type*}

/-- The external `S`-private neighborhood of `v` in `G` as a `Finset V`. -/
noncomputable def extPrivateFinset [Fintype V] (G : SimpleGraph V)
    (v : V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ w ∈ PaperLib.SimpleGraph.extPrivateNeighborSet G v (S : Set V)

/-- Coercion of `SimpleGraph.extPrivateFinset` to `Set V`. -/
@[simp, norm_cast]
lemma coe_extPrivateFinset [Fintype V] (G : SimpleGraph V)
    (v : V) (S : Finset V) :
    (G.extPrivateFinset v S : Set V) =
      PaperLib.SimpleGraph.extPrivateNeighborSet G v (S : Set V) := by
  classical
  ext w
  simp [extPrivateFinset]

/-- Characterization of membership in `G.extPrivateFinset v S`. -/
@[simp, grind =]
lemma mem_extPrivateFinset [Fintype V] (G : SimpleGraph V)
    (v w : V) (S : Finset V) :
    w ∈ G.extPrivateFinset v S ↔
      w ∉ S ∧ G.Adj v w ∧ ∀ u ∈ S, u ≠ v → ¬ G.Adj u w := by
  rw [← Finset.mem_coe, coe_extPrivateFinset, PaperLib.SimpleGraph.mem_extPrivateNeighborSet]
  simp only [Finset.mem_coe]

/-- When `v ∈ S`, `w ∈ PaperLib.SimpleGraph.extPrivateNeighborSet G v S` iff `w ∉ S` and
$N(w) \cap S = \{v\}$. -/
theorem mem_extPrivateNeighborSet_iff_inter_eq_singleton {G : SimpleGraph V} {S : Set V}
    {v w : V} (hv : v ∈ S) :
    w ∈ PaperLib.SimpleGraph.extPrivateNeighborSet G v S ↔
      w ∉ S ∧ G.neighborSet w ∩ S = {v} := by
  rw [PaperLib.SimpleGraph.mem_extPrivateNeighborSet]
  refine ⟨fun ⟨hwS, hvw, huniq⟩ ↦ ⟨hwS, Set.ext fun u ↦ ?_⟩, fun ⟨hwS, hinter⟩ ↦ ⟨hwS, ?_, ?_⟩⟩
  · simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨hwu, huS⟩ ↦ by_contra fun huv ↦ huniq u huS huv hwu.symm,
      fun h ↦ h ▸ ⟨hvw.symm, hv⟩⟩
  · have hv' : v ∈ G.neighborSet w ∩ S := hinter ▸ Set.mem_singleton v
    exact hv'.1.symm
  · intro u huS huv huw
    have hu' : u ∈ G.neighborSet w ∩ S := ⟨huw.symm, huS⟩
    rw [hinter, Set.mem_singleton_iff] at hu'
    exact huv hu'

/-- For `v ∈ S`, `PaperLib.SimpleGraph.extPrivateNeighborSet G v S` is nonempty iff `v` has an
external private neighbor with respect to `S`. -/
theorem extPrivateNeighborSet_nonempty_iff_hasExternalPrivateNeighbor {G : SimpleGraph V}
    {S : Set V} {v : V} (hv : v ∈ S) :
    (PaperLib.SimpleGraph.extPrivateNeighborSet G v S).Nonempty ↔
      PaperLib.SimpleGraph.HasExternalPrivateNeighbor G S v := by
  rw [PaperLib.SimpleGraph.hasExternalPrivateNeighbor_iff_exists_inter_eq_singleton hv]
  simp only [Set.Nonempty, mem_extPrivateNeighborSet_iff_inter_eq_singleton hv]
  exact exists_congr fun w ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨(h ▸ Set.mem_singleton v).1.symm, h⟩, fun h ↦ h.2⟩

/-- In a perfect dominating set `S`, every vertex `w ∉ S` belongs to the external `S`-private
neighborhood of a unique vertex `v ∈ S`. -/
theorem IsPerfectDomination.existsUnique_mem_extPrivateNeighborSet {G : SimpleGraph V}
    {S : Set V} (hS : G.IsPerfectDomination S) {w : V} (hw : w ∉ S) :
    ∃! v : V, v ∈ S ∧ w ∈ PaperLib.SimpleGraph.extPrivateNeighborSet G v S := by
  obtain ⟨v, ⟨hvS, hwv⟩, huniq⟩ := hS w hw
  refine ⟨v, ⟨hvS, (PaperLib.SimpleGraph.mem_extPrivateNeighborSet G v w S).mpr
    ⟨hw, hwv.symm, fun u huS huv huw ↦ ?_⟩⟩, ?_⟩
  · exact huv (huniq u ⟨huS, huw.symm⟩)
  · rintro v' ⟨hv'S, hwv'⟩
    exact huniq v' ⟨hv'S, (PaperLib.SimpleGraph.adj_of_mem_extPrivateNeighborSet hwv').symm⟩

/-- The external `S`-private neighborhoods of vertices in a perfect dominating set `S` are pairwise
disjoint. -/
theorem IsPerfectDomination.pairwiseDisjoint_extPrivateNeighborSet {G : SimpleGraph V}
    {S : Set V} (hS : G.IsPerfectDomination S) :
    S.PairwiseDisjoint (fun v ↦ PaperLib.SimpleGraph.extPrivateNeighborSet G v S) := by
  intro v₁ hv₁ v₂ hv₂ hne
  change Disjoint (PaperLib.SimpleGraph.extPrivateNeighborSet G v₁ S)
    (PaperLib.SimpleGraph.extPrivateNeighborSet G v₂ S)
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨v, -, hvuniq⟩ := hS.existsUnique_mem_extPrivateNeighborSet
    (PaperLib.SimpleGraph.not_mem_of_mem_extPrivateNeighborSet hw₁)
  exact hne ((hvuniq v₁ ⟨hv₁, hw₁⟩).trans (hvuniq v₂ ⟨hv₂, hw₂⟩).symm)

/-- The external `S`-private neighborhoods of vertices in a perfect dominating set `S` cover
`Sᶜ`. -/
theorem IsPerfectDomination.iUnion_extPrivateNeighborSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsPerfectDomination S) :
    (⋃ v ∈ S, PaperLib.SimpleGraph.extPrivateNeighborSet G v S) = Sᶜ := by
  ext w
  simp only [Set.mem_iUnion, Set.mem_compl_iff]
  refine ⟨fun ⟨v, _, hw⟩ ↦ PaperLib.SimpleGraph.not_mem_of_mem_extPrivateNeighborSet hw,
    fun hw ↦ ?_⟩
  obtain ⟨v, ⟨hvS, hwv⟩, -⟩ := hS.existsUnique_mem_extPrivateNeighborSet hw
  exact ⟨v, hvS, hwv⟩

/-- For a finite perfect dominating finset `S`, the external `S`-private neighbor finsets
partition `Sᶜ`. -/
theorem IsPerfectDomination.biUnion_extPrivateFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsPerfectDomination (S : Set V)) :
    S.biUnion (fun v ↦ G.extPrivateFinset v S) = Sᶜ := by
  rw [← Finset.coe_inj, Finset.coe_biUnion, Finset.coe_compl]
  simpa only [coe_extPrivateFinset] using hS.iUnion_extPrivateNeighborSet

/-- Partition cardinality identity for a finite perfect dominating finset:
$|V| = |S| + \sum_{v \in S} |\mathrm{EPN}(v, S)|$. -/
theorem IsPerfectDomination.card_eq_add_sum_card_extPrivateFinset
    [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsPerfectDomination (S : Set V)) :
    Fintype.card V = S.card + ∑ v ∈ S, (G.extPrivateFinset v S).card := by
  classical
  have hdisj : (S : Set V).PairwiseDisjoint (fun v ↦ G.extPrivateFinset v S) := by
    intro u hu v hv huv
    change Disjoint (G.extPrivateFinset u S) (G.extPrivateFinset v S)
    rw [← Finset.disjoint_coe, coe_extPrivateFinset, coe_extPrivateFinset]
    exact hS.pairwiseDisjoint_extPrivateNeighborSet hu hv huv
  have hcompl : Sᶜ.card = ∑ v ∈ S, (G.extPrivateFinset v S).card := by
    rw [← hS.biUnion_extPrivateFinset, Finset.card_biUnion hdisj]
  have hsum := Finset.card_add_card_compl S
  omega

end ExternalPrivateNeighbors

/-! ### 4. Efficient Closed Domination -/

section EfficientClosedDomination

variable {V W : Type*}

/-- A graph `G` admits **efficient closed domination** if there exists a subset `C` that is both a
dominating set and a closed-neighborhood `2`-packing of `G`. -/
def IsEfficientClosedDomination (G : SimpleGraph V) : Prop :=
  ∃ C : Set V, G.IsDominatingSet C ∧ G.IsTwoPacking C

/-- Definitional expansion of `SimpleGraph.IsEfficientClosedDomination`. -/
lemma isEfficientClosedDomination_def (G : SimpleGraph V) :
    G.IsEfficientClosedDomination = ∃ C : Set V, G.IsDominatingSet C ∧ G.IsTwoPacking C := rfl

/-- Characterization of `SimpleGraph.IsEfficientClosedDomination`. -/
@[simp, grind =]
lemma isEfficientClosedDomination_iff (G : SimpleGraph V) :
    G.IsEfficientClosedDomination ↔ ∃ C : Set V, G.IsDominatingSet C ∧ G.IsTwoPacking C :=
  Iff.rfl

/-- A graph admits efficient closed domination iff it admits a perfect code. -/
theorem isEfficientClosedDomination_iff_exists_isPerfectCode (G : SimpleGraph V) :
    G.IsEfficientClosedDomination ↔ ∃ C : Set V, G.IsPerfectCode C :=
  exists_congr fun _ ↦ isPerfectCode_iff_isDominatingSet_and_isTwoPacking.symm

/-- Graph isomorphisms preserve efficient closed domination. -/
theorem Iso.isEfficientClosedDomination_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsEfficientClosedDomination ↔ H.IsEfficientClosedDomination := by
  rw [isEfficientClosedDomination_iff_exists_isPerfectCode,
    isEfficientClosedDomination_iff_exists_isPerfectCode]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨e '' C, (e.isPerfectCode_image_iff).mpr hC⟩,
    fun ⟨D, hD⟩ ↦ ⟨e ⁻¹' D, (e.isPerfectCode_preimage_iff).mpr hD⟩⟩

/-- A finite graph admits efficient closed domination iff there is a finset `C` that is
simultaneously a $\gamma$-set and a $\rho$-set of `G`. -/
theorem isEfficientClosedDomination_iff_exists_dominationNumber_and_packingNumber [Fintype V]
    (G : SimpleGraph V) :
    G.IsEfficientClosedDomination ↔
      ∃ C : Finset V, G.IsDominatingSet (C : Set V) ∧ C.card = G.dominationNumber ∧
        G.IsTwoPacking (C : Set V) ∧ C.card = G.packingNumber := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨C, hdom, _, hpack, _⟩ ↦ ⟨C, hdom, hpack⟩⟩
  obtain ⟨C₀, hC₀⟩ := (isEfficientClosedDomination_iff_exists_isPerfectCode G).mp h
  refine ⟨C₀.toFinset, ?_, ?_, ?_, ?_⟩
  · simpa using hC₀.isDominatingSet
  · simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hC₀.dominationNumber_eq.symm
  · simpa using hC₀.isTwoPacking
  · have hpack : G.IsTwoPacking (C₀.toFinset : Set V) := by simpa using hC₀.isTwoPacking
    have hdom_card : C₀.toFinset.card = G.dominationNumber := by
      simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hC₀.dominationNumber_eq.symm
    exact le_antisymm
      (G.le_packingNumber_of_isTwoPacking hpack)
      (hdom_card ▸ G.packingNumber_le_dominationNumber)

/-- If a finite graph `G` admits efficient closed domination, then $\rho(G) = \gamma(G)$. -/
theorem IsEfficientClosedDomination.packingNumber_eq_dominationNumber [Fintype V]
    {G : SimpleGraph V} (h : G.IsEfficientClosedDomination) :
    G.packingNumber = G.dominationNumber := by
  obtain ⟨C, _, hdom, _, hpack⟩ :=
    (isEfficientClosedDomination_iff_exists_dominationNumber_and_packingNumber G).mp h
  exact hpack.symm.trans hdom

/-- If a finite graph `G` admits efficient closed domination, then $\gamma_p(G) = \gamma(G)$. -/
theorem IsEfficientClosedDomination.perfectDominationNumber_eq_dominationNumber [Fintype V]
    {G : SimpleGraph V} (h : G.IsEfficientClosedDomination) :
    G.perfectDominationNumber = G.dominationNumber := by
  obtain ⟨C, hC⟩ := (isEfficientClosedDomination_iff_exists_isPerfectCode G).mp h
  rw [hC.perfectDominationNumber_eq, hC.dominationNumber_eq]

/-- Every finite graph with domination number `1` admits efficient closed domination. -/
theorem isEfficientClosedDomination_of_dominationNumber_eq_one [Fintype V] {G : SimpleGraph V}
    (h : G.dominationNumber = 1) : G.IsEfficientClosedDomination := by
  obtain ⟨C, hdom, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hcard.trans h)
  exact ⟨{v}, by simpa using hdom, G.isTwoPacking_singleton v⟩

end EfficientClosedDomination

/-! ### 5. Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- The antipodal pair `{0, 3}` is a perfect dominating set of `cycleGraph 6`. -/
theorem isPerfectDomination_cycleGraph_six_pair :
    (cycleGraph 6).IsPerfectDomination ({0, 3} : Set (Fin 6)) :=
  isPerfectCode_cycleGraph_six_pair.isPerfectDomination

/-- The `6`-cycle admits efficient closed domination. -/
theorem isEfficientClosedDomination_cycleGraph_six :
    (cycleGraph 6).IsEfficientClosedDomination :=
  (isEfficientClosedDomination_iff_exists_isPerfectCode _).mpr
    ⟨{0, 3}, isPerfectCode_cycleGraph_six_pair⟩

/-- The `6`-cycle has domination number `2`. -/
theorem dominationNumber_cycleGraph_six : (cycleGraph 6).dominationNumber = 2 := by
  rw [isPerfectCode_cycleGraph_six_pair.dominationNumber_eq]
  have hset : ({0, 3} : Set (Fin 6)) = (({0, 3} : Finset (Fin 6)) : Set (Fin 6)) := by simp
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-- The `6`-cycle has perfect domination number `2`. -/
theorem perfectDominationNumber_cycleGraph_six : (cycleGraph 6).perfectDominationNumber = 2 := by
  rw [isEfficientClosedDomination_cycleGraph_six.perfectDominationNumber_eq_dominationNumber,
    dominationNumber_cycleGraph_six]

/-- The adjacent pair `{0, 1}` is a perfect dominating set of `cycleGraph 4`. -/
theorem isPerfectDomination_cycleGraph_four_pair :
    (cycleGraph 4).IsPerfectDomination ({0, 1} : Set (Fin 4)) := by
  have h : (cycleGraph 4).IsPerfectDomination (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    decide
  simpa using h

/-- The `4`-cycle has perfect domination number `2`. -/
theorem perfectDominationNumber_cycleGraph_four : (cycleGraph 4).perfectDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have h : (cycleGraph 4).IsPerfectDomination (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
      simpa using isPerfectDomination_cycleGraph_four_pair
    exact ((cycleGraph 4).perfectDominationNumber_le_of_isPerfectDomination h).trans_eq
      (by decide)
  · exact dominationNumber_cycleGraph_four ▸
      (cycleGraph 4).dominationNumber_le_perfectDominationNumber

/-- The `4`-cycle does not admit efficient closed domination. -/
theorem not_isEfficientClosedDomination_cycleGraph_four :
    ¬ (cycleGraph 4).IsEfficientClosedDomination := by
  rw [isEfficientClosedDomination_iff_exists_isPerfectCode]
  rintro ⟨C, hC⟩
  exact not_isPerfectCode_cycleGraph_four C hC

/-- The `5`-cycle has domination number `2`. -/
private lemma dominationNumber_cycleGraph_five : (cycleGraph 5).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom : (cycleGraph 5).IsDominatingSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
      decide
    exact ((cycleGraph 5).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)
  · obtain ⟨D, hD, hcard⟩ := (cycleGraph 5).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]
    by_contra hlt
    have hle : D.card ≤ 1 := by omega
    rcases D.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp at hD
    · have hDv : D = {v} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨⟨v, hv⟩, fun x hx ↦ Finset.card_le_one.mp hle x hx v hv⟩
      subst hDv
      have hn : v + 2 ∉ (({v} : Finset (Fin 5)) : Set (Fin 5)) := by
        fin_cases v <;> decide
      obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hD (v + 2)).resolve_left hn
      have hwv : w = v := by simpa using hw
      rw [hwv] at hadj
      revert hadj
      fin_cases v <;> decide

/-- Three consecutive vertices `{0, 1, 2}` form a perfect dominating set of `cycleGraph 5`. -/
theorem isPerfectDomination_cycleGraph_five_triple :
    (cycleGraph 5).IsPerfectDomination ({0, 1, 2} : Set (Fin 5)) := by
  have h :
      (cycleGraph 5).IsPerfectDomination (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
    decide
  simpa using h

/-- Strict separation benchmark: `cycleGraph 5` has $\gamma(C_5) = 2 < 3 = \gamma_p(C_5)$. -/
theorem perfectDominationNumber_cycleGraph_five : (cycleGraph 5).perfectDominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · have h :
        (cycleGraph 5).IsPerfectDomination (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
      simpa using isPerfectDomination_cycleGraph_five_triple
    exact ((cycleGraph 5).perfectDominationNumber_le_of_isPerfectDomination h).trans_eq
      (by decide)
  · have hnone : (Finset.univ.filter fun S : Finset (Fin 5) ↦
        S.card ≤ 2 ∧ (cycleGraph 5).IsPerfectDomination (S : Set (Fin 5))) = ∅ := by
      decide
    obtain ⟨S, hS, hcard⟩ :=
      (cycleGraph 5).exists_isPerfectDomination_card_eq_perfectDominationNumber
    rw [← hcard]
    by_contra hlt
    have hmem : S ∈ Finset.univ.filter fun T : Finset (Fin 5) ↦
        T.card ≤ 2 ∧ (cycleGraph 5).IsPerfectDomination (T : Set (Fin 5)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ S, by omega, hS⟩
    rw [hnone] at hmem
    exact Finset.notMem_empty S hmem

/-- The `5`-cycle does not admit efficient closed domination. -/
theorem not_isEfficientClosedDomination_cycleGraph_five :
    ¬ (cycleGraph 5).IsEfficientClosedDomination := by
  intro h
  have heq := h.perfectDominationNumber_eq_dominationNumber
  rw [perfectDominationNumber_cycleGraph_five, dominationNumber_cycleGraph_five] at heq
  omega

/-- Every center singleton `{r}` is a perfect code of `starGraph r`. -/
theorem isPerfectCode_starGraph_singleton {V : Type*} (r : V) :
    (starGraph r).IsPerfectCode {r} := by
  refine ⟨Set.pairwise_singleton _ _, fun v hv ↦ ?_⟩
  have hne : v ≠ r := fun h ↦ hv (h ▸ Set.mem_singleton r)
  exact ⟨r, ⟨Set.mem_singleton r, starGraph_center_adj' hne.symm⟩,
    fun u ⟨hu, _⟩ ↦ Set.mem_singleton_iff.mp hu⟩

/-- The `4`-vertex star `starGraph (0 : Fin 4)` has perfect domination number `1`. -/
theorem perfectDominationNumber_starGraph_four :
    (starGraph (0 : Fin 4)).perfectDominationNumber = 1 := by
  rw [(isPerfectCode_starGraph_singleton (0 : Fin 4)).perfectDominationNumber_eq]
  simp

/-- The `4`-vertex star `starGraph (0 : Fin 4)` admits efficient closed domination. -/
theorem isEfficientClosedDomination_starGraph_four :
    (starGraph (0 : Fin 4)).IsEfficientClosedDomination :=
  (isEfficientClosedDomination_iff_exists_isPerfectCode _).mpr
    ⟨{0}, isPerfectCode_starGraph_singleton 0⟩

end Witnesses

end SimpleGraph
