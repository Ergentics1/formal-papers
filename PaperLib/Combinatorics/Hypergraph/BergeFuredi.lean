module

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring

import PaperLib.Combinatorics.EdgeColoring.Vizing

/-!
# Loopless Hypergraphs, Two-Section Degrees, Helly Families, and the Berge–Füredi Conjecture

Looplessness (`Hypergraph.IsLoopless`), antirank (`Hypergraph.minRank`), two-section vertex and
maximum degrees (`Hypergraph.twoSectionDegree`, `Hypergraph.twoSectionMaxDegree`) with primal-graph
bridges, star-center formula, and linear flower degree-rank sandwich inequalities, the Helly
property (`Hypergraph.IsHelly`), the Naik–Rao–Shrikhande–Singhi (1980) clique-intersection theorem
with Fano sharpness at `k ^ 2 - k + 1`, and the Berge–Füredi edge-coloring conjecture
(`Hypergraph.BergeFurediConjecture`, `TauCeti.UniformHypergraph.BergeFurediConjecture`) with
unconditional proofs of the `2`-uniform case (via Vizing's theorem) and tightness on the Fano plane.

## Main declarations

- `Hypergraph.IsLoopless`, `isLoopless_def`, `isLoopless_iff`, `bot_isLoopless`,
  `trivialOn_isLoopless`, `IsLoopless.nontrivial_of_mem`, `IsLoopless.hasNonemptyEdges`,
  `IsLoopless.not_isLoop`, `IsLoopless.mono_edgeSet`, `isLoopless_iff_two_le_ncard`,
  `IsLoopless.two_le_ncard_of_finite_vertexSet`, `IsUniform.isLoopless`, `Hypergraph.minRank`,
  `minRank_def`, `bot_minRank`, `trivialOn_minRank`, `minRank_le_ncard_of_mem`,
  `two_le_minRank_of_isLoopless`, `two_le_minRank_of_finite_vertexSet`, `minRank_le_maxRank`,
  `IsUniform.minRank_eq`.
- `Hypergraph.twoSectionDegree`, `Hypergraph.twoSectionMaxDegree`,
  `twoSectionDegree_le_twoSectionMaxDegree`, `exists_twoSectionDegree_eq_twoSectionMaxDegree`,
  `primalGraph_degree_eq_twoSectionDegree`, `primalGraph_maxDegree_eq_twoSectionMaxDegree`,
  `twoSectionMaxDegree_add_one_eq_ncard_vertexSet_of_forall_mem`,
  `twoSectionDegree_le_sum_ncard_sub_one`, `twoSectionDegree_le_maxRank_sub_one_mul_degree`,
  `twoSectionMaxDegree_le_maxRank_sub_one_mul_maxDegree`,
  `IsLinear.twoSectionDegree_eq_sum_ncard_sub_one`,
  `IsLinear.twoSectionDegree_eq_mul_degree_of_isUniform`,
  `IsLinear.twoSectionMaxDegree_eq_mul_maxDegree_of_isUniform`,
  `IsLinear.minRank_sub_one_mul_degree_le_twoSectionDegree`,
  `IsLinear.minRank_sub_one_mul_maxDegree_le_twoSectionMaxDegree`,
  `IsLinear.minRank_sub_one_mul_maxDegree_le_and_le_maxRank`.
- `Hypergraph.IsHelly`, `isHelly_def`, `isHelly_iff`, `bot_isHelly`, `trivialOn_isHelly`,
  `isHelly_iff_forall_fin`, `isHelly_of_common_vertex`, `not_isHelly_fanoHypergraph`.
- `TauCeti.UniformHypergraph.IsLinear.exists_mem_forall_of_pairwise_not_disjoint`,
  `Hypergraph.IsLinear.exists_mem_forall_of_isUniform_of_pairwise_inter_nonempty`,
  `TauCeti.UniformHypergraph.fanoHypergraph_pairwise_not_disjoint_and_no_common_vertex`.
- `Hypergraph.BergeFurediConjectureFor`, `Hypergraph.BergeFurediConjecture`,
  `Hypergraph.bergeFurediConjecture_iff_forall_fintype`,
  `TauCeti.UniformHypergraph.BergeFurediConjecture`,
  `Hypergraph.BergeFurediConjecture.uniformHypergraph`,
  `Hypergraph.chromaticIndex_le_twoSectionMaxDegree_add_one_of_isUniform_two`,
  `Hypergraph.chromaticIndex_eq_twoSectionMaxDegree_add_one_fanoHypergraph`.
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace Hypergraph

/-! ### 1. Looplessness and Antirank (`minRank`) -/

section LooplessAndMinRank

variable {V : Type*}

/-- A hypergraph `H` is **loopless** if every hyperedge `e ∈ E(H)` is nontrivial (contains at least
two distinct vertices), excluding both the empty hyperedge and singleton loops. -/
def IsLoopless (H : Hypergraph V) : Prop := ∀ e ∈ E(H), e.Nontrivial

/-- Definitional unfolding of `Hypergraph.IsLoopless`. -/
lemma isLoopless_def (H : Hypergraph V) : H.IsLoopless ↔ ∀ e ∈ E(H), e.Nontrivial := Iff.rfl

/-- Characterization of `Hypergraph.IsLoopless`. -/
@[grind =] theorem isLoopless_iff {H : Hypergraph V} :
    H.IsLoopless ↔ ∀ e ∈ E(H), e.Nontrivial := Iff.rfl

/-- The empty hypergraph `⊥` is vacuously loopless. -/
@[simp] theorem bot_isLoopless : (⊥ : Hypergraph V).IsLoopless := by simp [isLoopless_def]

/-- The edgeless hypergraph `trivialOn s` is vacuously loopless. -/
@[simp] theorem trivialOn_isLoopless (s : Set V) : (trivialOn s).IsLoopless := by
  simp [isLoopless_def]

/-- Every hyperedge of a loopless hypergraph is nontrivial. -/
theorem IsLoopless.nontrivial_of_mem {H : Hypergraph V} (hl : H.IsLoopless) {e : Set V}
    (he : e ∈ E(H)) : e.Nontrivial := hl e he

/-- Every loopless hypergraph has nonempty hyperedges. -/
theorem IsLoopless.hasNonemptyEdges {H : Hypergraph V} (hl : H.IsLoopless) :
    H.HasNonemptyEdges := fun _ he ↦ (hl.nontrivial_of_mem he).nonempty

/-- A loopless hypergraph contains no singleton loop hyperedges. -/
theorem IsLoopless.not_isLoop {H : Hypergraph V} (hl : H.IsLoopless) {e : Set V} :
    ¬ H.IsLoop e := by
  rw [isLoop_iff_mem_edgeSet_and_singleton]
  rintro ⟨he, _, rfl⟩; exact Set.not_nontrivial_singleton (hl.nontrivial_of_mem he)

/-- Looplessness is hereditary under hyperedge inclusion `E(H₁) ⊆ E(H₂)`. -/
theorem IsLoopless.mono_edgeSet {H₁ H₂ : Hypergraph V} (hl : H₂.IsLoopless)
    (hsub : E(H₁) ⊆ E(H₂)) : H₁.IsLoopless := fun _ he ↦ hl.nontrivial_of_mem (hsub he)

/-- When every hyperedge of `H` is finite, `H` is loopless iff `2 ≤ e.ncard` for all `e ∈ E(H)`. -/
theorem isLoopless_iff_two_le_ncard {H : Hypergraph V} (hfin : ∀ e ∈ E(H), e.Finite) :
    H.IsLoopless ↔ ∀ e ∈ E(H), 2 ≤ e.ncard := by
  rw [isLoopless_def]; refine forall₂_congr fun e he ↦ ?_
  have _ : Finite e := (hfin e he).to_subtype
  rw [← Set.one_lt_ncard_iff_nontrivial]; omega

/-- On a hypergraph with finite vertex set `V(H)`, every hyperedge of a loopless hypergraph has
cardinality at least `2`. -/
theorem IsLoopless.two_le_ncard_of_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite)
    (hl : H.IsLoopless) {e : Set V} (he : e ∈ E(H)) : 2 ≤ e.ncard :=
  (isLoopless_iff_two_le_ncard fun _ h ↦ H.finite_of_mem_edgeSet hV h).mp hl e he

/-- Every `r`-uniform hypergraph with `2 ≤ r` is loopless. -/
theorem IsUniform.isLoopless {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) (hr : 2 ≤ r) :
    H.IsLoopless :=
  (isLoopless_iff_two_le_ncard fun _ he ↦ hu.finite_of_mem he).mpr fun _ he ↦
    hr.trans_eq (hu.ncard_eq he).symm

/-- The **antirank** (or *minimum rank*) of `H`: `sInf (Set.ncard '' E(H))` (`0` when `E(H) = ∅` or
when `E(H)` contains an infinite hyperedge). -/
noncomputable def minRank (H : Hypergraph V) : ℕ := sInf (Set.ncard '' E(H))

/-- Definitional unfolding of `Hypergraph.minRank`. -/
lemma minRank_def (H : Hypergraph V) : H.minRank = sInf (Set.ncard '' E(H)) := rfl

/-- The empty hypergraph `⊥` has antirank `0`. -/
@[simp] theorem bot_minRank : (⊥ : Hypergraph V).minRank = 0 := by simp [minRank_def]

/-- The edgeless hypergraph `trivialOn s` has antirank `0`. -/
@[simp] theorem trivialOn_minRank (s : Set V) : (trivialOn s).minRank = 0 := by simp [minRank_def]

/-- For every hyperedge `e ∈ E(H)`, `H.minRank ≤ e.ncard`. -/
theorem minRank_le_ncard_of_mem {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) :
    H.minRank ≤ e.ncard := Nat.sInf_le (Set.mem_image_of_mem Set.ncard he)

/-- Every nonempty loopless hypergraph whose hyperedges are finite has antirank at least `2`. -/
theorem two_le_minRank_of_isLoopless {H : Hypergraph V} (hfin : ∀ e ∈ E(H), e.Finite)
    (hl : H.IsLoopless) (hne : E(H).Nonempty) : 2 ≤ H.minRank := by
  rw [minRank_def]; refine le_csInf (hne.image Set.ncard) ?_
  rintro _ ⟨e, he, rfl⟩; exact (isLoopless_iff_two_le_ncard hfin).mp hl e he

/-- Every nonempty loopless hypergraph with a finite vertex set has antirank at least `2`. -/
theorem two_le_minRank_of_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite)
    (hl : H.IsLoopless) (hne : E(H).Nonempty) : 2 ≤ H.minRank :=
  two_le_minRank_of_isLoopless (fun _ he ↦ H.finite_of_mem_edgeSet hV he) hl hne

/-- In a hypergraph with a finite nonempty hyperedge set, `H.minRank ≤ H.maxRank`. -/
theorem minRank_le_maxRank {H : Hypergraph V} (hE : E(H).Finite) (hne : E(H).Nonempty) :
    H.minRank ≤ H.maxRank :=
  let ⟨_, he⟩ := hne; (H.minRank_le_ncard_of_mem he).trans (H.le_maxRank_of_mem hE he)

/-- Every nonempty `r`-uniform hypergraph has antirank `r`. -/
theorem IsUniform.minRank_eq {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    (hne : E(H).Nonempty) : H.minRank = r := by
  have himg : (E(H).image Set.ncard).Nonempty := hne.image Set.ncard
  obtain ⟨e₀, he₀⟩ := hne
  refine le_antisymm ((H.minRank_le_ncard_of_mem he₀).trans_eq (hu.ncard_eq he₀)) ?_
  rw [minRank_def]; refine le_csInf himg ?_
  rintro _ ⟨e, he, rfl⟩; exact (hu.ncard_eq he).ge

end LooplessAndMinRank

/-! ### 2. Two-Section Degrees, Primal-Graph Identification, and Degree Sandwich Bounds -/

section TwoSectionDegrees

variable {V : Type*}

/-- The **two-section degree** `deg_2(u)` of `u` in `H`: `(H.neighborSet u).ncard` (`0` if
`H.neighborSet u` is infinite). -/
noncomputable def twoSectionDegree (H : Hypergraph V) (u : V) : ℕ := (H.neighborSet u).ncard

/-- Definitional unfolding of `Hypergraph.twoSectionDegree`. -/
lemma twoSectionDegree_def (H : Hypergraph V) (u : V) :
    H.twoSectionDegree u = (H.neighborSet u).ncard := rfl

/-- The **maximum two-section degree** `Δ([H]_2)` of `H`: `sSup (H.twoSectionDegree '' V(H))`
(`0` when `V(H) = ∅` or when two-section degrees on `V(H)` are unbounded). -/
noncomputable def twoSectionMaxDegree (H : Hypergraph V) : ℕ := sSup (H.twoSectionDegree '' V(H))

/-- Definitional unfolding of `Hypergraph.twoSectionMaxDegree`. -/
lemma twoSectionMaxDegree_def (H : Hypergraph V) :
    H.twoSectionMaxDegree = sSup (H.twoSectionDegree '' V(H)) := rfl

/-- Every vertex has two-section degree `0` in `⊥`. -/
@[simp] theorem bot_twoSectionDegree (u : V) : (⊥ : Hypergraph V).twoSectionDegree u = 0 := by
  have hemp : (⊥ : Hypergraph V).neighborSet u = ∅ :=
    Set.eq_empty_of_subset ((⊥ : Hypergraph V).neighborSet_subset_vertexSet u) rfl
  rw [twoSectionDegree_def, hemp, Set.ncard_empty]

/-- Every vertex has two-section degree `0` in `trivialOn s`. -/
@[simp] theorem trivialOn_twoSectionDegree (s : Set V) (u : V) :
    (trivialOn s).twoSectionDegree u = 0 := by
  rw [twoSectionDegree_def, show (trivialOn s).neighborSet u = ∅ by ext w; simp [Adj]]; simp

/-- The empty hypergraph `⊥` has maximum two-section degree `0`. -/
@[simp] theorem bot_twoSectionMaxDegree : (⊥ : Hypergraph V).twoSectionMaxDegree = 0 := by
  simp [twoSectionMaxDegree_def]

/-- The edgeless hypergraph `trivialOn s` has maximum two-section degree `0`. -/
@[simp] theorem trivialOn_twoSectionMaxDegree (s : Set V) :
    (trivialOn s).twoSectionMaxDegree = 0 :=
  Nat.eq_zero_of_le_zero <| csSup_le' <| by rintro _ ⟨u, _, rfl⟩; simp

/-- Every vertex outside `V(H)` has two-section degree `0` in `H`. -/
theorem twoSectionDegree_eq_zero_of_notMem {H : Hypergraph V} {u : V} (hu : u ∉ V(H)) :
    H.twoSectionDegree u = 0 := by
  have hemp : H.neighborSet u = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hw ↦
    let ⟨_, e, he, hue, _⟩ := mem_neighborSet_iff.mp hw
    hu (H.mem_vertexSet_of_mem_edgeSet he hue)
  rw [twoSectionDegree_def, hemp, Set.ncard_empty]

/-- When `V(H)` is finite, `H.twoSectionDegree u ≤ H.twoSectionMaxDegree` holds unconditionally for
every `u : V` (both inside and outside `V(H)`). -/
theorem twoSectionDegree_le_twoSectionMaxDegree {H : Hypergraph V} (hV : V(H).Finite) (u : V) :
    H.twoSectionDegree u ≤ H.twoSectionMaxDegree := by
  by_cases hu : u ∈ V(H)
  · exact le_csSup (hV.image H.twoSectionDegree).bddAbove
      (Set.mem_image_of_mem H.twoSectionDegree hu)
  · rw [H.twoSectionDegree_eq_zero_of_notMem hu]; exact Nat.zero_le _

/-- When `V(H)` is finite and nonempty, some vertex `v ∈ V(H)` attains
`H.twoSectionDegree v = H.twoSectionMaxDegree`. -/
theorem exists_twoSectionDegree_eq_twoSectionMaxDegree {H : Hypergraph V} (hV : V(H).Finite)
    (hne : V(H).Nonempty) : ∃ v ∈ V(H), H.twoSectionDegree v = H.twoSectionMaxDegree := by
  rw [twoSectionMaxDegree_def]
  exact (Set.mem_image _ _ _).mp <|
    Nat.sSup_mem (hne.image H.twoSectionDegree) (hV.image H.twoSectionDegree).bddAbove

/-- On a finite ground type `V`, the vertex degree in `H.primalGraph` agrees identically with
`H.twoSectionDegree`. -/
@[simp] theorem primalGraph_degree_eq_twoSectionDegree (H : Hypergraph V) [Fintype V]
    [DecidableRel H.primalGraph.Adj] (u : V) :
    H.primalGraph.degree u = H.twoSectionDegree u := by
  rw [← H.primalGraph.card_neighborSet_eq_degree u, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, H.primalGraph_neighborSet u, twoSectionDegree_def]

/-- On a finite ground type `V`, the maximum degree of `H.primalGraph` agrees identically with
`H.twoSectionMaxDegree`. -/
@[simp] theorem primalGraph_maxDegree_eq_twoSectionMaxDegree (H : Hypergraph V) [Fintype V]
    [DecidableRel H.primalGraph.Adj] :
    H.primalGraph.maxDegree = H.twoSectionMaxDegree := by
  refine le_antisymm
    (H.primalGraph.maxDegree_le_of_forall_degree_le H.twoSectionMaxDegree fun v ↦ by
      rw [H.primalGraph_degree_eq_twoSectionDegree v]
      exact H.twoSectionDegree_le_twoSectionMaxDegree (Set.toFinite V(H)) v) ?_
  rw [twoSectionMaxDegree_def]; refine csSup_le' ?_
  rintro _ ⟨v, _, rfl⟩
  rw [← H.primalGraph_degree_eq_twoSectionDegree v]; exact H.primalGraph.degree_le_maxDegree v

/-- **Star-center two-section identity.** If `V(H)` is finite, `V(H) = ⋃₀ E(H)`, `E(H)` is
nonempty, and `c₀` belongs to every hyperedge in `E(H)`, then `c₀` attains `H.twoSectionMaxDegree`
and `H.twoSectionMaxDegree + 1 = V(H).ncard`. -/
theorem twoSectionMaxDegree_add_one_eq_ncard_vertexSet_of_forall_mem {H : Hypergraph V} {c₀ : V}
    (hV : V(H).Finite) (hcov : V(H) = ⋃₀ E(H)) (hne : E(H).Nonempty)
    (hc₀ : ∀ e ∈ E(H), c₀ ∈ e) :
    H.twoSectionDegree c₀ = H.twoSectionMaxDegree ∧
      H.twoSectionMaxDegree + 1 = V(H).ncard := by
  obtain ⟨e₀, he₀⟩ := hne
  have hc₀V : c₀ ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he₀ (hc₀ e₀ he₀)
  have hnbr_c₀ : H.neighborSet c₀ = V(H) \ {c₀} := by
    ext w; simp only [mem_neighborSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hne', hAdj⟩ ↦ ⟨H.neighborSet_subset_vertexSet c₀ ⟨hne', hAdj⟩, hne'⟩, ?_⟩
    rintro ⟨hwV, hwc₀⟩; rw [hcov, Set.mem_sUnion] at hwV
    obtain ⟨e, he, hwe⟩ := hwV; exact ⟨hwc₀, e, he, hc₀ e he, hwe⟩
  have hc₀_deg_add : H.twoSectionDegree c₀ + 1 = V(H).ncard := by
    rw [twoSectionDegree_def, hnbr_c₀]; exact Set.ncard_sdiff_singleton_add_one hc₀V hV
  have hmax : H.twoSectionDegree c₀ = H.twoSectionMaxDegree := by
    refine le_antisymm (H.twoSectionDegree_le_twoSectionMaxDegree hV c₀) ?_
    rw [twoSectionMaxDegree_def]; refine csSup_le' ?_
    rintro _ ⟨v, hvV, rfl⟩
    have hv_le : H.twoSectionDegree v ≤ (V(H) \ {v}).ncard := by
      rw [twoSectionDegree_def]
      exact Set.ncard_le_ncard
        (fun w hw ↦ ⟨H.neighborSet_subset_vertexSet v hw, (mem_neighborSet_iff.mp hw).1⟩) hV.sdiff
    have hv_add := Set.ncard_sdiff_singleton_add_one hvV hV
    omega
  exact ⟨hmax, hmax ▸ hc₀_deg_add⟩

private lemma neighborSet_toFinset_eq_biUnion {H : Hypergraph V} (hV : V(H).Finite) (u : V)
    [DecidableEq V] :
    (hV.subset (H.neighborSet_subset_vertexSet u)).toFinset =
      (H.finite_incEdges hV u).toFinset.biUnion
        (fun e ↦ (hV.inter_of_left e).toFinset.erase u) ∧
      ∀ e ∈ (H.finite_incEdges hV u).toFinset,
        #((hV.inter_of_left e).toFinset.erase u) = e.ncard - 1 := by
  refine ⟨?_, fun e heI ↦ ?_⟩
  · ext w
    simp only [Set.Finite.mem_toFinset, mem_neighborSet_iff, Finset.mem_biUnion,
      mem_incEdges_iff, Finset.mem_erase, Set.mem_inter_iff]
    exact ⟨fun ⟨hwu, e, he, hue, hwe⟩ ↦
        ⟨e, ⟨he, hue⟩, hwu, H.mem_vertexSet_of_mem_edgeSet he hwe, hwe⟩,
      fun ⟨e, ⟨he, hue⟩, hwu, _, hwe⟩ ↦ ⟨hwu, e, he, hue, hwe⟩⟩
  · obtain ⟨heE, hue⟩ := mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp heI)
    have hinter : V(H) ∩ e = e := Set.inter_eq_right.mpr (H.subset_vertexSet_of_mem_edgeSet heE)
    have humem : u ∈ (hV.inter_of_left e).toFinset :=
      (Set.Finite.mem_toFinset _).mpr ⟨H.mem_vertexSet_of_mem_edgeSet heE hue, hue⟩
    rw [Finset.card_erase_of_mem humem,
      ← Set.ncard_eq_toFinset_card (V(H) ∩ e) (hV.inter_of_left e), hinter]

/-- **Subadditive flower upper bound on two-section degree.** When `V(H)` is finite,
`H.twoSectionDegree u ≤ ∑ e ∈ (H.finite_incEdges hV u).toFinset, (e.ncard - 1)`. -/
theorem twoSectionDegree_le_sum_ncard_sub_one {H : Hypergraph V} (hV : V(H).Finite) (u : V) :
    H.twoSectionDegree u ≤ ∑ e ∈ (H.finite_incEdges hV u).toFinset, (e.ncard - 1) := by
  classical
  obtain ⟨hbiU, hcard⟩ := neighborSet_toFinset_eq_biUnion hV u
  rw [twoSectionDegree_def,
    Set.ncard_eq_toFinset_card _ (hV.subset (H.neighborSet_subset_vertexSet u)), hbiU]
  exact Finset.card_biUnion_le.trans (Finset.sum_congr rfl hcard).le

/-- When `V(H)` is finite, `H.twoSectionDegree u ≤ (H.maxRank - 1) * H.degree u` for all `u : V`. -/
theorem twoSectionDegree_le_maxRank_sub_one_mul_degree {H : Hypergraph V} (hV : V(H).Finite)
    (u : V) : H.twoSectionDegree u ≤ (H.maxRank - 1) * H.degree u := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  calc H.twoSectionDegree u
      ≤ ∑ e ∈ (H.finite_incEdges hV u).toFinset, (e.ncard - 1) :=
        H.twoSectionDegree_le_sum_ncard_sub_one hV u
    _ ≤ ∑ _e ∈ (H.finite_incEdges hV u).toFinset, (H.maxRank - 1) :=
        Finset.sum_le_sum fun e heI ↦ Nat.sub_le_sub_right
          (H.le_maxRank_of_mem hE (mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp heI)).1) 1
    _ = (H.maxRank - 1) * H.degree u := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, degree_def,
          Set.ncard_eq_toFinset_card _ (H.finite_incEdges hV u)]

/-- When `V(H)` is finite, `H.twoSectionMaxDegree ≤ (H.maxRank - 1) * H.maxDegree`. -/
theorem twoSectionMaxDegree_le_maxRank_sub_one_mul_maxDegree {H : Hypergraph V}
    (hV : V(H).Finite) : H.twoSectionMaxDegree ≤ (H.maxRank - 1) * H.maxDegree := by
  rw [twoSectionMaxDegree_def]; refine csSup_le' ?_
  rintro _ ⟨u, huV, rfl⟩
  exact (H.twoSectionDegree_le_maxRank_sub_one_mul_degree hV u).trans
    (Nat.mul_le_mul_left _ (H.degree_le_maxDegree hV huV))

/-- **Exact flower identity for linear hypergraphs.** When `V(H)` is finite and `H` is linear,
`H.twoSectionDegree u = ∑ e ∈ (H.finite_incEdges hV u).toFinset, (e.ncard - 1)`. -/
theorem IsLinear.twoSectionDegree_eq_sum_ncard_sub_one {H : Hypergraph V} (hV : V(H).Finite)
    (hlin : H.IsLinear) (u : V) :
    H.twoSectionDegree u = ∑ e ∈ (H.finite_incEdges hV u).toFinset, (e.ncard - 1) := by
  classical
  obtain ⟨hbiU, hcard⟩ := neighborSet_toFinset_eq_biUnion hV u
  have hdisj :
      (((H.finite_incEdges hV u).toFinset : Finset (Set V)) : Set (Set V)).PairwiseDisjoint
        (fun e ↦ (hV.inter_of_left e).toFinset.erase u) := by
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨he₁E, hu₁⟩ :=
      mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp (Finset.mem_coe.mp he₁))
    obtain ⟨he₂E, hu₂⟩ :=
      mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp (Finset.mem_coe.mp he₂))
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    obtain ⟨hwu, hw₁e⟩ := Finset.mem_erase.mp hw₁
    obtain ⟨_, hw₂e⟩ := Finset.mem_erase.mp hw₂
    exact hwu (hlin.inter_subsingleton he₁E he₂E hne
      ⟨((Set.Finite.mem_toFinset _).mp hw₁e).2, ((Set.Finite.mem_toFinset _).mp hw₂e).2⟩
      ⟨hu₁, hu₂⟩)
  rw [twoSectionDegree_def,
    Set.ncard_eq_toFinset_card _ (hV.subset (H.neighborSet_subset_vertexSet u)), hbiU,
    Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard]

/-- In a `k`-uniform linear hypergraph with finite vertex set `V(H)`, every vertex satisfies
`H.twoSectionDegree u = (k - 1) * H.degree u`. -/
theorem IsLinear.twoSectionDegree_eq_mul_degree_of_isUniform {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hlin : H.IsLinear) (hu : H.IsUniform k) (u : V) :
    H.twoSectionDegree u = (k - 1) * H.degree u := by
  rw [hlin.twoSectionDegree_eq_sum_ncard_sub_one hV u]
  have hcongr : ∀ e ∈ (H.finite_incEdges hV u).toFinset, e.ncard - 1 = k - 1 := fun e heI ↦ by
    rw [hu.ncard_eq (mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp heI)).1]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm, degree_def,
    Set.ncard_eq_toFinset_card _ (H.finite_incEdges hV u)]

private lemma exists_degree_eq_maxDegree {H : Hypergraph V} (hV : V(H).Finite)
    (hne : V(H).Nonempty) : ∃ v ∈ V(H), H.degree v = H.maxDegree := by
  rw [maxDegree_def]
  exact (Set.mem_image _ _ _).mp <|
    Nat.sSup_mem (hne.image H.degree) (hV.image H.degree).bddAbove

/-- In a `k`-uniform linear hypergraph with finite vertex set `V(H)`,
`H.twoSectionMaxDegree = (k - 1) * H.maxDegree`. -/
theorem IsLinear.twoSectionMaxDegree_eq_mul_maxDegree_of_isUniform {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hlin : H.IsLinear) (hu : H.IsUniform k) :
    H.twoSectionMaxDegree = (k - 1) * H.maxDegree := by
  rcases V(H).eq_empty_or_nonempty with hemp | hne
  · simp [twoSectionMaxDegree_def, maxDegree_def, hemp]
  · refine le_antisymm ?_ ?_
    · rw [twoSectionMaxDegree_def]; refine csSup_le' ?_
      rintro _ ⟨u, huV, rfl⟩
      rw [hlin.twoSectionDegree_eq_mul_degree_of_isUniform hV hu u]
      exact Nat.mul_le_mul_left _ (H.degree_le_maxDegree hV huV)
    · obtain ⟨v, _, hvmax⟩ := exists_degree_eq_maxDegree hV hne
      rw [← hvmax, ← hlin.twoSectionDegree_eq_mul_degree_of_isUniform hV hu v]
      exact H.twoSectionDegree_le_twoSectionMaxDegree hV v

/-- In a linear hypergraph with finite vertex set `V(H)`,
`(H.minRank - 1) * H.degree u ≤ H.twoSectionDegree u` for every `u : V`. -/
theorem IsLinear.minRank_sub_one_mul_degree_le_twoSectionDegree {H : Hypergraph V}
    (hV : V(H).Finite) (hlin : H.IsLinear) (u : V) :
    (H.minRank - 1) * H.degree u ≤ H.twoSectionDegree u := by
  rw [hlin.twoSectionDegree_eq_sum_ncard_sub_one hV u]
  calc (H.minRank - 1) * H.degree u
      = ∑ _e ∈ (H.finite_incEdges hV u).toFinset, (H.minRank - 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, degree_def,
            Set.ncard_eq_toFinset_card _ (H.finite_incEdges hV u)]
    _ ≤ ∑ e ∈ (H.finite_incEdges hV u).toFinset, (e.ncard - 1) :=
          Finset.sum_le_sum fun e heI ↦ Nat.sub_le_sub_right
            (H.minRank_le_ncard_of_mem
              (mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp heI)).1) 1

/-- In a linear hypergraph with finite vertex set `V(H)`,
`(H.minRank - 1) * H.maxDegree ≤ H.twoSectionMaxDegree`. -/
theorem IsLinear.minRank_sub_one_mul_maxDegree_le_twoSectionMaxDegree {H : Hypergraph V}
    (hV : V(H).Finite) (hlin : H.IsLinear) :
    (H.minRank - 1) * H.maxDegree ≤ H.twoSectionMaxDegree := by
  rcases V(H).eq_empty_or_nonempty with hemp | hne
  · simp [twoSectionMaxDegree_def, maxDegree_def, hemp]
  · obtain ⟨v, _, hvmax⟩ := exists_degree_eq_maxDegree hV hne
    rw [← hvmax]
    exact (hlin.minRank_sub_one_mul_degree_le_twoSectionDegree hV v).trans
      (H.twoSectionDegree_le_twoSectionMaxDegree hV v)

/-- **Linear hypergraph two-section sandwich inequality.** For any linear hypergraph `H` with
finite vertex set `V(H)`,
`(H.minRank - 1) * H.maxDegree ≤ H.twoSectionMaxDegree ≤ (H.maxRank - 1) * H.maxDegree`. -/
theorem IsLinear.minRank_sub_one_mul_maxDegree_le_and_le_maxRank {H : Hypergraph V}
    (hV : V(H).Finite) (hlin : H.IsLinear) :
    (H.minRank - 1) * H.maxDegree ≤ H.twoSectionMaxDegree ∧
      H.twoSectionMaxDegree ≤ (H.maxRank - 1) * H.maxDegree :=
  ⟨hlin.minRank_sub_one_mul_maxDegree_le_twoSectionMaxDegree hV,
    H.twoSectionMaxDegree_le_maxRank_sub_one_mul_maxDegree hV⟩

end TwoSectionDegrees

end Hypergraph

/-! ### 3. Fano Pairwise-Intersection Helpers -/

namespace TauCeti.UniformHypergraph

private lemma fanoHypergraph_edges_pairwise_not_disjoint {e₁ e₂ : Finset (Fin 7)}
    (he₁ : e₁ ∈ fanoHypergraph.edges) (he₂ : e₂ ∈ fanoHypergraph.edges) :
    ¬ Disjoint e₁ e₂ := by
  intro hdisj
  have hne : e₁ ≠ e₂ := fun hEq ↦ by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [fanoHypergraph.edge_card e₁ he₁]; decide)
    exact Finset.disjoint_left.mp hdisj hx (hEq ▸ hx)
  let R : Finset (Finset (Fin 7)) := (fanoHypergraph.edges.erase e₁).erase e₂
  have he₂_er : e₂ ∈ fanoHypergraph.edges.erase e₁ := Finset.mem_erase.mpr ⟨hne.symm, he₂⟩
  have hR_card : #R = 5 := by
    rw [Finset.card_erase_of_mem he₂_er, Finset.card_erase_of_mem he₁, card_edges_fanoHypergraph]
  let φ := R.equivFin
  let c : Finset (Fin 7) → ℕ := fun e ↦ if heR : e ∈ R then (φ ⟨e, heR⟩).1 + 1 else 0
  have hcol6 : fanoHypergraph.IsEdgeColorable 6 := by
    refine ⟨c, fun e _ ↦ ?_, fun f₁ hf₁ f₂ hf₂ hfne hnd hEq ↦ ?_⟩
    · by_cases heR : e ∈ R <;> simp only [c, heR, ↓reduceDIte]
      · have hlt := (φ ⟨e, heR⟩).2; omega
      · decide
    · by_cases hf₁R : f₁ ∈ R <;> by_cases hf₂R : f₂ ∈ R <;>
        simp only [c, hf₁R, hf₂R, ↓reduceDIte] at hEq
      · exact hfne (congrArg Subtype.val (φ.injective (Fin.ext (Nat.add_right_cancel hEq))))
      · omega
      · omega
      · have hf₁_or : f₁ = e₁ ∨ f₁ = e₂ := by_contra fun h ↦ hf₁R <| Finset.mem_erase.mpr
          ⟨(not_or.mp h).2, Finset.mem_erase.mpr ⟨(not_or.mp h).1, hf₁⟩⟩
        have hf₂_or : f₂ = e₁ ∨ f₂ = e₂ := by_contra fun h ↦ hf₂R <| Finset.mem_erase.mpr
          ⟨(not_or.mp h).2, Finset.mem_erase.mpr ⟨(not_or.mp h).1, hf₂⟩⟩
        rcases hf₁_or with rfl | rfl <;> rcases hf₂_or with rfl | rfl
        · exact hfne rfl
        · exact hnd hdisj
        · exact hnd hdisj.symm
        · exact hfne rfl
  have hle6 : fanoHypergraph.chromaticIndex ≤ 6 := chromaticIndex_le_iff.mpr hcol6
  rw [chromaticIndex_fanoHypergraph] at hle6; omega

private lemma fanoHypergraph_no_common_vertex :
    ¬ ∃ u : Fin 7, ∀ e ∈ fanoHypergraph.edges, u ∈ e := by
  rintro ⟨u, hu⟩
  have hdeg := degree_fanoHypergraph u
  rw [degree_def, incEdges_def, Finset.filter_true_of_mem hu, card_edges_fanoHypergraph] at hdeg
  omega

end TauCeti.UniformHypergraph

/-! ### 4. The Helly Property -/

namespace Hypergraph

section Helly

variable {V : Type*}

/-- A hypergraph `H` is **Helly** (has the *Helly property*) if every nonempty finite subfamily
`ℱ ⊆ E(H)` whose members intersect pairwise has nonempty total intersection `⋂ e ∈ ℱ, e`. -/
def IsHelly (H : Hypergraph V) : Prop :=
  ∀ ℱ : Finset (Set V), ℱ.Nonempty → (ℱ : Set (Set V)) ⊆ E(H) →
    (∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ, (e₁ ∩ e₂).Nonempty) → (⋂ e ∈ ℱ, e).Nonempty

/-- Definitional unfolding of `Hypergraph.IsHelly`. -/
lemma isHelly_def (H : Hypergraph V) :
    H.IsHelly ↔ ∀ ℱ : Finset (Set V), ℱ.Nonempty → (ℱ : Set (Set V)) ⊆ E(H) →
      (∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ, (e₁ ∩ e₂).Nonempty) → (⋂ e ∈ ℱ, e).Nonempty := Iff.rfl

/-- Characterization of `Hypergraph.IsHelly`. -/
@[grind =] theorem isHelly_iff {H : Hypergraph V} :
    H.IsHelly ↔ ∀ ℱ : Finset (Set V), ℱ.Nonempty → (ℱ : Set (Set V)) ⊆ E(H) →
      (∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ, (e₁ ∩ e₂).Nonempty) → (⋂ e ∈ ℱ, e).Nonempty := Iff.rfl

/-- The empty hypergraph `⊥` is vacuously Helly. -/
@[simp] theorem bot_isHelly : (⊥ : Hypergraph V).IsHelly :=
  fun _ ⟨_, he⟩ hsub _ ↦ False.elim (hsub he)

/-- The edgeless hypergraph `trivialOn s` is vacuously Helly. -/
@[simp] theorem trivialOn_isHelly (s : Set V) : (trivialOn s).IsHelly :=
  fun _ ⟨_, he⟩ hsub _ ↦ False.elim (hsub he)

/-- Indexed-tuple characterization of `Hypergraph.IsHelly`: `H` is Helly if and only if every
pairwise intersecting tuple `f : Fin (n + 1) → Set V` in `E(H)` has nonempty intersection. -/
theorem isHelly_iff_forall_fin {H : Hypergraph V} :
    H.IsHelly ↔ ∀ (n : ℕ) (f : Fin (n + 1) → Set V), (∀ i, f i ∈ E(H)) →
      (∀ i j, (f i ∩ f j).Nonempty) → (⋂ i, f i).Nonempty := by
  classical
  rw [isHelly_def]; constructor
  · intro hH n f hf hinter
    let ℱ : Finset (Set V) := Finset.univ.image f
    have hsub : (ℱ : Set (Set V)) ⊆ E(H) := fun e he ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨i, _, rfl⟩; exact hf i
    have hpair : ∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ, (e₁ ∩ e₂).Nonempty := fun e₁ he₁ e₂ he₂ ↦ by
      rcases Finset.mem_image.mp he₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨j, _, rfl⟩; exact hinter i j
    obtain ⟨x, hx⟩ := hH ℱ (Finset.univ_nonempty.image f) hsub hpair
    exact ⟨x, Set.mem_iInter.mpr fun i ↦
      Set.mem_iInter₂.mp hx (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩
  · intro hall ℱ hne hsub hinter
    have h1 : 1 ≤ #ℱ := Finset.one_le_card.mpr hne
    let φ : Fin ((#ℱ - 1) + 1) ≃ ℱ := (finCongr (Nat.sub_add_cancel h1)).trans ℱ.equivFin.symm
    obtain ⟨x, hx⟩ := hall (#ℱ - 1) (fun i ↦ (φ i).1) (fun i ↦ hsub (φ i).2)
      (fun i j ↦ hinter _ (φ i).2 _ (φ j).2)
    refine ⟨x, Set.mem_iInter₂.mpr fun e he ↦ ?_⟩
    simpa only [Equiv.apply_symm_apply] using Set.mem_iInter.mp hx (φ.symm ⟨e, he⟩)

/-- Any hypergraph whose hyperedges share a common vertex `x` is Helly. -/
theorem isHelly_of_common_vertex {H : Hypergraph V} (h : ∃ x, ∀ e ∈ E(H), x ∈ e) : H.IsHelly := by
  obtain ⟨x, hx⟩ := h; rw [isHelly_def]
  exact fun _ _ hsub _ ↦ ⟨x, Set.mem_iInter₂.mpr fun e he ↦ hx e (hsub he)⟩

/-- The Fano plane `fanoHypergraph.toHypergraph` is not Helly. -/
theorem not_isHelly_fanoHypergraph :
    ¬ TauCeti.UniformHypergraph.fanoHypergraph.toHypergraph.IsHelly := by
  rw [isHelly_def]; intro hH
  let ℱ : Finset (Set (Fin 7)) :=
    TauCeti.UniformHypergraph.fanoHypergraph.edges.image fun e : Finset (Fin 7) ↦ (e : Set (Fin 7))
  have hne : ℱ.Nonempty := (Finset.card_pos.mp
    (by rw [TauCeti.UniformHypergraph.card_edges_fanoHypergraph]; decide)).image _
  have hsub : (ℱ : Set (Set (Fin 7))) ⊆
      E(TauCeti.UniformHypergraph.fanoHypergraph.toHypergraph) := fun s hs ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs) with ⟨e, he, rfl⟩
    exact TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he
  have hpair : ∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ, (e₁ ∩ e₂).Nonempty := fun s₁ hs₁ s₂ hs₂ ↦ by
    rcases Finset.mem_image.mp hs₁ with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨e₂, he₂, rfl⟩
    obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp
      (TauCeti.UniformHypergraph.fanoHypergraph_edges_pairwise_not_disjoint he₁ he₂)
    exact ⟨v, hv₁, hv₂⟩
  obtain ⟨u, hu⟩ := hH ℱ hne hsub hpair
  exact TauCeti.UniformHypergraph.fanoHypergraph_no_common_vertex
    ⟨u, fun e he ↦ Set.mem_iInter₂.mp hu (e : Set (Fin 7)) (Finset.mem_image_of_mem _ he)⟩

end Helly

end Hypergraph

/-! ### 5. Naik–Rao–Shrikhande–Singhi Clique-Intersection Theorem (1980) -/

namespace TauCeti.UniformHypergraph

section NaikRaoShrikhandeSinghi

/-- **Naik–Rao–Shrikhande–Singhi clique-intersection theorem (1980)** for `UniformHypergraph`:
in a `k`-uniform linear hypergraph `H`, every pairwise intersecting subfamily `ℱ ⊆ H.edges` of
cardinality strictly exceeding `k ^ 2 - k + 1` shares a common vertex `u`. -/
theorem IsLinear.exists_mem_forall_of_pairwise_not_disjoint {k : ℕ} {V : Type*}
    {H : UniformHypergraph k V} (hlin : H.IsLinear) {ℱ : Finset (Finset V)} (hℱ : ℱ ⊆ H.edges)
    (hinter : ∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ, ¬ Disjoint e₁ e₂) (hcard : k ^ 2 - k + 1 < #ℱ) :
    ∃ u : V, ∀ e ∈ ℱ, u ∈ e := by
  classical
  by_contra! hno
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (show 0 < #ℱ by omega)
  have hk_pos : 1 ≤ k := by
    obtain ⟨x, hx, _⟩ := Finset.not_disjoint_iff.mp (hinter e₀ he₀ e₀ he₀)
    have hpos : 0 < #e₀ := Finset.card_pos.mpr ⟨x, hx⟩
    rw [H.edge_card e₀ (hℱ he₀)] at hpos; omega
  have hdeg_le : ∀ u ∈ e₀, #((ℱ.filter (u ∈ ·)).erase e₀) ≤ k - 1 := by
    intro u hue₀
    obtain ⟨f, hfℱ, huf⟩ := hno u
    let ℱu := ℱ.filter (u ∈ ·)
    have hsub : ℱu ⊆ f.biUnion (fun w ↦ ℱu.filter (w ∈ ·)) := fun e he ↦ by
      obtain ⟨w, hwe, hwf⟩ := Finset.not_disjoint_iff.mp
        (hinter e (Finset.mem_filter.mp he).1 f hfℱ)
      exact Finset.mem_biUnion.mpr ⟨w, hwf, Finset.mem_filter.mpr ⟨he, hwe⟩⟩
    have hfib : ∀ w ∈ f, #(ℱu.filter (w ∈ ·)) ≤ 1 := fun w hwf ↦
      Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by_contra fun hne ↦ by
        obtain ⟨⟨he₁ℱ, hu₁⟩, hw₁⟩ := (Finset.mem_filter.mp he₁).imp_left Finset.mem_filter.mp
        obtain ⟨⟨he₂ℱ, hu₂⟩, hw₂⟩ := (Finset.mem_filter.mp he₂).imp_left Finset.mem_filter.mp
        have huw : u = w :=
          Finset.card_le_one.mp (hlin.card_inter_le_one (hℱ he₁ℱ) (hℱ he₂ℱ) hne)
            u (Finset.mem_inter.mpr ⟨hu₁, hu₂⟩) w (Finset.mem_inter.mpr ⟨hw₁, hw₂⟩)
        exact huf (huw ▸ hwf)
    have hℱu_le : #ℱu ≤ k :=
      (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum hfib).trans_eq (by
          rw [Finset.sum_const, H.edge_card f (hℱ hfℱ), smul_eq_mul, mul_one])
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he₀, hue₀⟩)]
    exact Nat.sub_le_sub_right hℱu_le 1
  have herase_sub : ℱ.erase e₀ ⊆ e₀.biUnion (fun u ↦ (ℱ.filter (u ∈ ·)).erase e₀) := fun e he ↦ by
    obtain ⟨hne, heℱ⟩ := Finset.mem_erase.mp he
    obtain ⟨u, hue, hue₀⟩ := Finset.not_disjoint_iff.mp (hinter e heℱ e₀ he₀)
    exact Finset.mem_biUnion.mpr
      ⟨u, hue₀, Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨heℱ, hue⟩⟩⟩
  have herase_le : #(ℱ.erase e₀) ≤ k ^ 2 - k := by
    calc #(ℱ.erase e₀)
        ≤ #(e₀.biUnion (fun u ↦ (ℱ.filter (u ∈ ·)).erase e₀)) := Finset.card_le_card herase_sub
      _ ≤ ∑ u ∈ e₀, #((ℱ.filter (u ∈ ·)).erase e₀) := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ e₀, (k - 1) := Finset.sum_le_sum hdeg_le
      _ = k * (k - 1) := by rw [Finset.sum_const, H.edge_card e₀ (hℱ he₀), smul_eq_mul]
      _ = k ^ 2 - k := by rw [Nat.mul_sub_left_distrib, sq, mul_one]
  rw [Finset.card_erase_of_mem he₀] at herase_le; omega

/-- **Sharpness of Naik–Rao–Shrikhande–Singhi at `k ^ 2 - k + 1` (`k = 3`).** The Fano plane has
`3 ^ 2 - 3 + 1 = 7` pairwise intersecting edges and no common vertex. -/
theorem fanoHypergraph_pairwise_not_disjoint_and_no_common_vertex :
    #fanoHypergraph.edges = 3 ^ 2 - 3 + 1 ∧
      (∀ e₁ ∈ fanoHypergraph.edges, ∀ e₂ ∈ fanoHypergraph.edges, ¬ Disjoint e₁ e₂) ∧
      ¬ ∃ u : Fin 7, ∀ e ∈ fanoHypergraph.edges, u ∈ e :=
  ⟨by rw [card_edges_fanoHypergraph]; decide,
    fun _ he₁ _ he₂ ↦ fanoHypergraph_edges_pairwise_not_disjoint he₁ he₂,
    fanoHypergraph_no_common_vertex⟩

end NaikRaoShrikhandeSinghi

end TauCeti.UniformHypergraph

namespace Hypergraph

/-- **Naik–Rao–Shrikhande–Singhi clique-intersection theorem (1980)** for set-based `Hypergraph`:
in a `k`-uniform linear hypergraph `H`, every finite pairwise intersecting subfamily `ℱ ⊆ E(H)`
satisfying `k ^ 2 - k + 1 < ℱ.ncard` contains a common vertex `u ∈ V(H)`. -/
theorem IsLinear.exists_mem_forall_of_isUniform_of_pairwise_inter_nonempty {k : ℕ} {V : Type*}
    {H : Hypergraph V} (hu : H.IsUniform k) (hlin : H.IsLinear) {ℱ : Set (Set V)}
    (hℱ : ℱ ⊆ E(H)) (hfin : ℱ.Finite) (hinter : ∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ, (e₁ ∩ e₂).Nonempty)
    (hcard : k ^ 2 - k + 1 < ℱ.ncard) : ∃ u ∈ V(H), ∀ e ∈ ℱ, u ∈ e := by
  classical
  let toFin : ↥hfin.toFinset → Finset V :=
    fun e ↦ (hu.finite_of_mem (hℱ (hfin.mem_toFinset.mp e.2))).toFinset
  have hcoe : ∀ e : ↥hfin.toFinset, (toFin e : Set V) = e.1 := fun _ ↦ Set.Finite.coe_toFinset _
  have hinj : Function.Injective toFin := fun e₁ e₂ hEq ↦
    Subtype.ext ((hcoe e₁).symm.trans ((congrArg SetLike.coe hEq).trans (hcoe e₂)))
  let ℱ' : Finset (Finset V) := hfin.toFinset.attach.image toFin
  let H₀ : TauCeti.UniformHypergraph k V :=
    { edges := ℱ'
      edge_card := fun f hf ↦ by
        rcases Finset.mem_image.mp hf with ⟨e, _, rfl⟩
        rw [← Set.ncard_coe_finset, hcoe e]; exact hu.ncard_eq (hℱ (hfin.mem_toFinset.mp e.2)) }
  have hlin₀ : H₀.IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff]; intro f₁ hf₁ f₂ hf₂ hne
    rcases Finset.mem_image.mp hf₁ with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp hf₂ with ⟨e₂, _, rfl⟩
    refine Finset.card_le_one.mpr fun a ha b hb ↦ hlin.inter_subsingleton
      (hℱ (hfin.mem_toFinset.mp e₁.2)) (hℱ (hfin.mem_toFinset.mp e₂.2))
      (fun hEq ↦ hne (Finset.coe_injective (by rw [hcoe e₁, hcoe e₂, hEq])))
      ⟨by rw [← hcoe e₁]; exact (Finset.mem_inter.mp ha).1,
        by rw [← hcoe e₂]; exact (Finset.mem_inter.mp ha).2⟩
      ⟨by rw [← hcoe e₁]; exact (Finset.mem_inter.mp hb).1,
        by rw [← hcoe e₂]; exact (Finset.mem_inter.mp hb).2⟩
  have hinter₀ : ∀ f₁ ∈ ℱ', ∀ f₂ ∈ ℱ', ¬ Disjoint f₁ f₂ := fun f₁ hf₁ f₂ hf₂ ↦ by
    rcases Finset.mem_image.mp hf₁ with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp hf₂ with ⟨e₂, _, rfl⟩
    obtain ⟨v, hv₁, hv₂⟩ := hinter e₁.1 (hfin.mem_toFinset.mp e₁.2) e₂.1 (hfin.mem_toFinset.mp e₂.2)
    exact Finset.not_disjoint_iff.mpr
      ⟨v, Finset.mem_coe.mp (by rwa [hcoe e₁]), Finset.mem_coe.mp (by rwa [hcoe e₂])⟩
  have hcard₀ : k ^ 2 - k + 1 < #ℱ' := by
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_attach,
      ← Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨u, hu_all⟩ :=
    hlin₀.exists_mem_forall_of_pairwise_not_disjoint Finset.Subset.rfl hinter₀ hcard₀
  have hallℱ : ∀ e ∈ ℱ, u ∈ e := fun e he ↦ by
    have heT : e ∈ hfin.toFinset := hfin.mem_toFinset.mpr he
    have hu_mem : u ∈ (toFin ⟨e, heT⟩ : Set V) :=
      hu_all _ (Finset.mem_image_of_mem toFin (Finset.mem_attach _ ⟨e, heT⟩))
    rwa [hcoe ⟨e, heT⟩] at hu_mem
  obtain ⟨e₀, he₀⟩ := Set.nonempty_of_ncard_ne_zero (s := ℱ) (by omega)
  exact ⟨u, H.mem_vertexSet_of_mem_edgeSet (hℱ he₀) (hallℱ e₀ he₀), hallℱ⟩

/-! ### 6. The Berge–Füredi Conjecture and Proved Special Cases -/

section BergeFuredi

variable {U V : Type*}

private lemma image_equiv_isLinear {H : Hypergraph U} (φ : U ≃ V) (hlin : H.IsLinear) :
    (H.image φ).IsLinear := by
  rw [isLinear_def]
  rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
  rcases hx₁ with ⟨u₁, hu₁e₁, rfl⟩; rcases hx₂ with ⟨u₁', hu₁e₂, hu₁_eq⟩
  obtain rfl := φ.injective hu₁_eq
  rcases hy₁ with ⟨u₂, hu₂e₁, rfl⟩; rcases hy₂ with ⟨u₂', hu₂e₂, hu₂_eq⟩
  obtain rfl := φ.injective hu₂_eq
  exact congrArg φ (hlin.inter_subsingleton he₁ he₂ (fun hEq ↦ hne (congrArg _ hEq))
    ⟨hu₁e₁, hu₁e₂⟩ ⟨hu₂e₁, hu₂e₂⟩)

private lemma image_equiv_isLoopless {H : Hypergraph U} (φ : U ≃ V) (hl : H.IsLoopless) :
    (H.image φ).IsLoopless := by
  rw [isLoopless_def]; rintro _ ⟨e, he, rfl⟩; exact (hl.nontrivial_of_mem he).image φ.injective

private lemma image_equiv_twoSectionDegree (H : Hypergraph U) (φ : U ≃ V) (u : U) :
    (H.image φ).twoSectionDegree (φ u) = H.twoSectionDegree u := by
  have hnbr : (H.image φ).neighborSet (φ u) = φ '' H.neighborSet u := by
    ext w; simp only [mem_neighborSet_iff, Adj, mem_edgeSet_image, Set.mem_image]
    constructor
    · rintro ⟨hw, _, ⟨e, he, rfl⟩, ⟨x, hxe, hxEq⟩, ⟨y, hye, rfl⟩⟩
      obtain rfl := φ.injective hxEq
      exact ⟨y, ⟨fun hEq ↦ hw (congrArg φ hEq), e, he, hxe, hye⟩, rfl⟩
    · rintro ⟨y, ⟨hyu, e, he, hue, hye⟩, rfl⟩
      exact ⟨φ.injective.ne hyu, φ '' e, ⟨e, he, rfl⟩, ⟨u, hue, rfl⟩, ⟨y, hye, rfl⟩⟩
  rw [twoSectionDegree_def, twoSectionDegree_def, hnbr, Set.ncard_image_of_injective _ φ.injective]

private lemma image_equiv_twoSectionMaxDegree (H : Hypergraph U) (φ : U ≃ V) :
    (H.image φ).twoSectionMaxDegree = H.twoSectionMaxDegree := by
  have himg : (H.image φ).twoSectionDegree '' V(H.image φ) = H.twoSectionDegree '' V(H) := by
    ext d; simp only [image_vertexSet, Set.mem_image]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hEq⟩ ↦
        ⟨u, hu, (H.image_equiv_twoSectionDegree φ u).symm.trans hEq⟩,
      fun ⟨u, hu, hEq⟩ ↦ ⟨φ u, ⟨u, hu, rfl⟩, (H.image_equiv_twoSectionDegree φ u).trans hEq⟩⟩
  rw [twoSectionMaxDegree_def, twoSectionMaxDegree_def, himg]

private lemma image_equiv_isEdgeColorable (H : Hypergraph U) (φ : U ≃ V) {ℓ : ℕ}
    (hc : H.IsEdgeColorable ℓ) : (H.image φ).IsEdgeColorable ℓ := by
  obtain ⟨c, hc⟩ := hc
  let ψ : E(H.image φ) → E(H) := fun e ↦
    ⟨φ.symm '' e.1, by
      rcases e.2 with ⟨f, hf, hEq⟩
      have hback : φ.symm '' e.1 = f := by rw [← hEq]; ext x; simp
      rwa [hback]⟩
  refine ⟨fun e ↦ c (ψ e), fun {e₁ e₂} hadj hEq ↦ ?_⟩
  obtain ⟨hne, x, hx₁, hx₂⟩ := lineGraph_adj.mp hadj
  have hψ_ne : ψ e₁ ≠ ψ e₂ := fun h ↦ hne <| Subtype.ext <| by
    have hval : φ.symm '' e₁.1 = φ.symm '' e₂.1 := congrArg Subtype.val h
    calc e₁.1 = φ '' (φ.symm '' e₁.1) := by ext z; simp
      _ = φ '' (φ.symm '' e₂.1) := by rw [hval]
      _ = e₂.1 := by ext z; simp
  exact hc (lineGraph_adj.mpr ⟨hψ_ne, φ.symm x, ⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩) hEq

private lemma image_equiv_chromaticIndex (H : Hypergraph U) (φ : U ≃ V) :
    (H.image φ).chromaticIndex = H.chromaticIndex := by
  have hback : (H.image φ).image φ.symm = H := by rw [Hypergraph.image_image]; ext <;> simp
  have hiff : ∀ ℓ, (H.image φ).IsEdgeColorable ℓ ↔ H.IsEdgeColorable ℓ := fun _ ↦
    ⟨fun h ↦ hback ▸ image_equiv_isEdgeColorable (H.image φ) φ.symm h,
      image_equiv_isEdgeColorable H φ⟩
  simp only [chromaticIndex_def, hiff]

/-- The **Berge–Füredi bound** `χ'(H) ≤ Δ([H]_2) + 1` on an individual hypergraph `H`
(C. Berge, *Ann. New York Acad. Sci.* 555 (1989), 40–44; *Discrete Math.* 165–166 (1997),
61–70). -/
def BergeFurediConjectureFor (H : Hypergraph V) : Prop :=
  H.chromaticIndex ≤ H.twoSectionMaxDegree + 1

/-- Definitional unfolding of `Hypergraph.BergeFurediConjectureFor`. -/
lemma bergeFurediConjectureFor_def (H : Hypergraph V) :
    H.BergeFurediConjectureFor ↔ H.chromaticIndex ≤ H.twoSectionMaxDegree + 1 := Iff.rfl

/-- Characterization of `Hypergraph.BergeFurediConjectureFor`. -/
@[simp, grind =] theorem bergeFurediConjectureFor_iff {H : Hypergraph V} :
    H.BergeFurediConjectureFor ↔ H.chromaticIndex ≤ H.twoSectionMaxDegree + 1 := Iff.rfl

/-- On a finite ground type `V`, `H.BergeFurediConjectureFor` is equivalent to
`H.chromaticIndex ≤ H.primalGraph.maxDegree + 1`. -/
theorem bergeFurediConjectureFor_iff_primalGraph {H : Hypergraph V} [Fintype V]
    [DecidableRel H.primalGraph.Adj] :
    H.BergeFurediConjectureFor ↔ H.chromaticIndex ≤ H.primalGraph.maxDegree + 1 := by
  rw [bergeFurediConjectureFor_iff, H.primalGraph_maxDegree_eq_twoSectionMaxDegree]

/-- **The Berge–Füredi Conjecture** (C. Berge, *Ann. New York Acad. Sci.* 555 (1989), 40–44;
*Discrete Math.* 165–166 (1997), 61–70, Conjecture 2; attributed independently to Z. Füredi):
every finite linear loopless hypergraph `H` satisfies `χ'(H) ≤ Δ([H]_2) + 1`. -/
def BergeFurediConjecture : Prop :=
  ∀ (n : ℕ) (H : Hypergraph (Fin n)), H.IsLinear → H.IsLoopless → H.BergeFurediConjectureFor

/-- Definitional unfolding of `Hypergraph.BergeFurediConjecture`. -/
lemma bergeFurediConjecture_def :
    BergeFurediConjecture ↔ ∀ (n : ℕ) (H : Hypergraph (Fin n)),
      H.IsLinear → H.IsLoopless → H.BergeFurediConjectureFor := Iff.rfl

/-- Universe-polymorphic finite-ground-type equivalence for `Hypergraph.BergeFurediConjecture`. -/
theorem bergeFurediConjecture_iff_forall_fintype.{u} :
    BergeFurediConjecture ↔ ∀ (W : Type u) [Fintype W] (H : Hypergraph W),
      H.IsLinear → H.IsLoopless → H.BergeFurediConjectureFor := by
  rw [bergeFurediConjecture_def]; constructor
  · intro hBF W _ H hlin hl
    let φ : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    have h := hBF (Fintype.card W) (H.image φ) (image_equiv_isLinear φ hlin)
      (image_equiv_isLoopless φ hl)
    rwa [bergeFurediConjectureFor_iff, image_equiv_chromaticIndex H φ,
      image_equiv_twoSectionMaxDegree H φ, ← bergeFurediConjectureFor_iff] at h
  · intro hall n H hlin hl
    let φ : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    have h := hall (ULift.{u} (Fin n)) (H.image φ) (image_equiv_isLinear φ hlin)
      (image_equiv_isLoopless φ hl)
    rwa [bergeFurediConjectureFor_iff, image_equiv_chromaticIndex H φ,
      image_equiv_twoSectionMaxDegree H φ, ← bergeFurediConjectureFor_iff] at h

end BergeFuredi

end Hypergraph

namespace TauCeti.UniformHypergraph

/-- **The Uniform Berge–Füredi Conjecture** (C. Berge, *Ann. New York Acad. Sci.* 555 (1989),
40–44; *Discrete Math.* 165–166 (1997), 61–70): every linear `k`-uniform hypergraph (`2 ≤ k`) on a
nonempty finite vertex set `Fin n` satisfies `χ'(H) ≤ (k - 1) * Δ(H) + 1`. -/
def BergeFurediConjecture : Prop :=
  ∀ (k n : ℕ) [NeZero n] (H : UniformHypergraph k (Fin n)),
    2 ≤ k → H.IsLinear → H.chromaticIndex ≤ (k - 1) * H.maxDegree + 1

/-- Definitional unfolding of `TauCeti.UniformHypergraph.BergeFurediConjecture`. -/
lemma bergeFurediConjecture_def :
    BergeFurediConjecture ↔ ∀ (k n : ℕ) [NeZero n] (H : UniformHypergraph k (Fin n)),
      2 ≤ k → H.IsLinear → H.chromaticIndex ≤ (k - 1) * H.maxDegree + 1 := Iff.rfl

private lemma toHypergraph_maxDegree_eq {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (H : UniformHypergraph k V) :
    H.toHypergraph.maxDegree = H.maxDegree := by
  have hdeg : ∀ v : V, H.toHypergraph.degree v = H.degree v := fun v ↦ by
    rw [H.toHypergraph_degree_eq_card_filter v, degree_def, incEdges_def]
  refine le_antisymm ?_ (H.maxDegree_le_of_forall_degree_le fun v ↦ by
    rw [← hdeg v]; exact H.toHypergraph.degree_le_maxDegree (Set.toFinite _) (by simp))
  rw [Hypergraph.maxDegree_def]; refine csSup_le' ?_
  rintro _ ⟨v, _, rfl⟩; rw [hdeg v]; exact H.degree_le_maxDegree v

end TauCeti.UniformHypergraph

namespace Hypergraph

/-- `Hypergraph.BergeFurediConjecture` implies `TauCeti.UniformHypergraph.BergeFurediConjecture`. -/
theorem BergeFurediConjecture.uniformHypergraph (hBF : BergeFurediConjecture) :
    TauCeti.UniformHypergraph.BergeFurediConjecture := by
  rw [TauCeti.UniformHypergraph.bergeFurediConjecture_def]; intro k n _ H hk hlin
  have hlin' : H.toHypergraph.IsLinear := H.isLinear_iff_toHypergraph.mp hlin
  have hl' : H.toHypergraph.IsLoopless := H.isUniform_toHypergraph.isLoopless hk
  have hbound := bergeFurediConjectureFor_iff.mp (hBF n H.toHypergraph hlin' hl')
  rw [H.toHypergraph_chromaticIndex,
    hlin'.twoSectionMaxDegree_eq_mul_maxDegree_of_isUniform
      (Set.toFinite _) H.isUniform_toHypergraph,
    TauCeti.UniformHypergraph.toHypergraph_maxDegree_eq H] at hbound
  exact hbound

/-- **Unconditional `2`-uniform case of the Berge–Füredi bound (via Vizing's theorem).** Every
`2`-uniform hypergraph `H` with finite vertex set `V(H)` satisfies
`H.chromaticIndex ≤ H.twoSectionMaxDegree + 1`. -/
theorem chromaticIndex_le_twoSectionMaxDegree_add_one_of_isUniform_two {V : Type*}
    {H : Hypergraph V} (hV : V(H).Finite) (hu : H.IsUniform 2) :
    H.chromaticIndex ≤ H.twoSectionMaxDegree + 1 := by
  classical
  have hfinU : Finite V(H) := hV.to_subtype
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  let G : SimpleGraph V(H) := H.primalGraph.comap Subtype.val
  have hsurj : ∀ e : E(H), ∃ q : G.edgeSet, Subtype.val '' {u : V(H) | u ∈ q.1} = e.1 := by
    intro e
    obtain ⟨x, y, hxy, he_eq⟩ := Set.ncard_eq_two.mp (hu.ncard_eq e.2)
    have hxV : x ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet e.2 (by simp [he_eq])
    have hyV : y ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet e.2 (by simp [he_eq])
    let x' : V(H) := ⟨x, hxV⟩
    let y' : V(H) := ⟨y, hyV⟩
    have hadj : G.Adj x' y' := ⟨hxy, e.1, e.2, by simp [x', he_eq], by simp [y', he_eq]⟩
    refine ⟨⟨s(x', y'), hadj⟩, Set.ext fun z ↦ ?_⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sym2.mem_iff, he_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨x', Or.inl rfl, rfl⟩
      · exact ⟨y', Or.inr rfl, rfl⟩
  choose φ hφ using hsurj
  have hφ_adj : ∀ {e₁ e₂ : E(H)}, H.lineGraph.Adj e₁ e₂ → G.lineGraph.Adj (φ e₁) (φ e₂) := by
    intro e₁ e₂ hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj.mp hadj
    have hqne : φ e₁ ≠ φ e₂ := fun hEq ↦ hne <| Subtype.ext <| by rw [← hφ e₁, ← hφ e₂, hEq]
    rw [← hφ e₁] at hv₁; rw [← hφ e₂] at hv₂
    rcases hv₁ with ⟨u₁, hu₁, rfl⟩
    rcases hv₂ with ⟨u₂, hu₂, hu₂_eq⟩
    obtain rfl := Subtype.ext hu₂_eq
    exact SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hqne, u₂, hu₁, hu₂⟩
  have hcolG : G.lineGraph.Colorable (G.maxDegree + 1) := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
    exact_mod_cast G.chromaticNumber_lineGraph_le_maxDegree_add_one
  obtain ⟨C⟩ := hcolG
  have hcolH : H.IsEdgeColorable (G.maxDegree + 1) :=
    ⟨fun e ↦ C (φ e), fun {_ _} hadj ↦ C.valid (hφ_adj hadj)⟩
  have hGmax : G.maxDegree ≤ H.twoSectionMaxDegree :=
    G.maxDegree_le_of_forall_degree_le H.twoSectionMaxDegree fun u ↦ by
      have hdeg_eq : G.degree u = H.twoSectionDegree u.1 := by
        rw [← G.card_neighborSet_eq_degree u, ← Nat.card_eq_fintype_card, twoSectionDegree_def,
          ← Nat.card_coe_set_eq]
        exact Nat.card_congr
          { toFun := fun w ↦ ⟨w.1.1, mem_neighborSet_iff.mpr ⟨w.2.1.symm, w.2.2⟩⟩
            invFun := fun w ↦ ⟨⟨w.1, H.neighborSet_subset_vertexSet u.1 w.2⟩,
              ⟨(mem_neighborSet_iff.mp w.2).1.symm, (mem_neighborSet_iff.mp w.2).2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hdeg_eq]; exact H.twoSectionDegree_le_twoSectionMaxDegree hV u.1
  exact ((H.chromaticIndex_le_iff (H.finite_edgeSet_of_finite_vertexSet hV)).mpr hcolH).trans
    (Nat.add_le_add_right hGmax 1)

/-- **Tightness of the Berge–Füredi bound on the Fano plane (`7 = 6 + 1`).** -/
theorem chromaticIndex_eq_twoSectionMaxDegree_add_one_fanoHypergraph :
    TauCeti.UniformHypergraph.fanoHypergraph.toHypergraph.chromaticIndex =
      TauCeti.UniformHypergraph.fanoHypergraph.toHypergraph.twoSectionMaxDegree + 1 := by
  have hlin : TauCeti.UniformHypergraph.fanoHypergraph.toHypergraph.IsLinear :=
    TauCeti.UniformHypergraph.fanoHypergraph.isLinear_iff_toHypergraph.mp
      TauCeti.UniformHypergraph.isLinear_fanoHypergraph
  rw [TauCeti.UniformHypergraph.fanoHypergraph.toHypergraph_chromaticIndex,
    TauCeti.UniformHypergraph.chromaticIndex_fanoHypergraph,
    hlin.twoSectionMaxDegree_eq_mul_maxDegree_of_isUniform (Set.toFinite _)
      TauCeti.UniformHypergraph.fanoHypergraph.isUniform_toHypergraph,
    TauCeti.UniformHypergraph.toHypergraph_maxDegree_eq,
    TauCeti.UniformHypergraph.maxDegree_fanoHypergraph]

end Hypergraph
