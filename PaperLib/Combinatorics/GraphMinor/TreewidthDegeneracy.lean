module

public import PaperLib.Combinatorics.GraphMinor.NiceTreeDecomp
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Treewidth–Degeneracy Inequality and Independent Set Lower Bounds

This module establishes the foundational bridge from Robertson–Seymour treewidth to graph
degeneracy, derives quantitative independent-set size lower bounds from proper colorings,
degeneracy, treewidth, and topological planarity (via Euler's bound, in Lean with standard
axioms), and records concrete `[Nontrivial]` and sharpness witnesses:

1. **Treewidth bounds minimum degree and degeneracy**:
   - Re-exports `SimpleGraph.HasTreewidthLe.induce` and `SimpleGraph.treewidth_induce_le` from
     `PaperLib.Combinatorics.GraphMinor.NiceTreeDecomp`.
   - `SimpleGraph.HasTreewidthLe.exists_ncard_neighborSet_le` and
     `SimpleGraph.HasTreewidthLe.exists_degree_le`: every nonempty finite graph of treewidth at
     most `k` has a vertex of degree at most `k` (via chordal supergraphs, simplicial vertices,
     and `IsChordal.treewidth_eq_cliqueNum_sub_one`).
   - `SimpleGraph.HasTreewidthLe.isSubgraphDegenerate`,
     `SimpleGraph.HasTreewidthLe.isDegenerate`, `SimpleGraph.degeneracy_le_treewidth`, and
     `PaperLib.GraphMinor.minDegree_le_treewidth`: every graph of treewidth at most `k` (on an
     arbitrary vertex type) is `k`-subgraph-degenerate, and finite graphs satisfy
     `G.minDegree ≤ G.degeneracy ≤ G.treewidth`.
2. **Independent set size lower bounds**:
   - `SimpleGraph.Colorable.exists_isIndepSet_card_ge_ceil_div` and
     `SimpleGraph.Colorable.ceil_div_le_indepNum`: any `k`-colorable finite graph (`0 < k`)
     contains an independent set of cardinality `⌈|V| / k⌉₊`.
   - `SimpleGraph.IsSubgraphDegenerate.exists_isIndepSet_card_ge_ceil_div`,
     `SimpleGraph.IsDegenerate.exists_isIndepSet_card_ge_ceil_div`, and
     `SimpleGraph.le_indepNum_of_isSubgraphDegenerate`: `k`-degenerate finite graphs contain an
     independent set of size `⌈|V| / (k + 1)⌉₊`.
   - `SimpleGraph.HasTreewidthLe.exists_isIndepSet_card_ge_ceil_div` and
     `SimpleGraph.HasTreewidthLe.ceil_div_le_indepNum`: graphs with `HasTreewidthLe k` contain
     an independent set of size `⌈|V| / (k + 1)⌉₊`.
   - `SimpleGraph.IsTopologicallyPlanar.exists_isIndepSet_card_ge_ceil_div` and
     `SimpleGraph.IsTopologicallyPlanar.ceil_div_six_le_indepNum`: finite topologically planar
     graphs contain an independent set of size `⌈|V| / 6⌉₊` under standard Lean axioms (via
     Euler `5`-degeneracy).
3. **Concrete `[Nontrivial]` and sharpness witnesses**:
   - `completeGraph (Fin 4)`, `cycleGraph 4`, and `completeGraph (Fin 5)` sharpness witnesses.

## Main declarations

* `SimpleGraph.HasTreewidthLe.exists_ncard_neighborSet_le`,
  `SimpleGraph.IsChordal.exists_degree_le_treewidth`,
  `SimpleGraph.HasTreewidthLe.exists_degree_le`, `SimpleGraph.exists_degree_le_treewidth`,
  `SimpleGraph.HasTreewidthLe.isSubgraphDegenerate`, `SimpleGraph.HasTreewidthLe.isDegenerate`,
  `SimpleGraph.HasTreewidthLe.degeneracy_le`, `SimpleGraph.degeneracy_le_treewidth`,
  `PaperLib.GraphMinor.minDegree_le_treewidth`.
* `SimpleGraph.Colorable.exists_isIndepSet_card_ge_ceil_div`,
  `SimpleGraph.Colorable.ceil_div_le_indepNum`,
  `SimpleGraph.IsSubgraphDegenerate.exists_isIndepSet_card_ge_ceil_div`,
  `SimpleGraph.IsDegenerate.exists_isIndepSet_card_ge_ceil_div`,
  `SimpleGraph.le_indepNum_of_isSubgraphDegenerate`,
  `SimpleGraph.le_indepNum_of_isDegenerate`,
  `SimpleGraph.ceil_div_degeneracy_add_one_le_indepNum`,
  `SimpleGraph.HasTreewidthLe.exists_isIndepSet_card_ge_ceil_div`,
  `SimpleGraph.HasTreewidthLe.ceil_div_le_indepNum`,
  `SimpleGraph.ceil_div_treewidth_add_one_le_indepNum`,
  `SimpleGraph.IsTopologicallyPlanar.exists_isIndepSet_card_ge_ceil_div`,
  `SimpleGraph.IsTopologicallyPlanar.ceil_div_six_le_indepNum`.
* `SimpleGraph.indepNum_cycleGraph_four`,
  `SimpleGraph.treewidthDegeneracy_witness_completeGraph_fin_four`,
  `SimpleGraph.treewidthDegeneracy_witness_cycleGraph_four`,
  `SimpleGraph.treewidthDegeneracy_sharpness_completeGraph_fin_five`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Treewidth Bounds Minimum Degree and Degeneracy -/

section TreewidthDegeneracy

variable {V : Type*}

/-- Every nonempty finite chordal simple graph possesses a vertex of degree at most
`G.treewidth`. -/
theorem IsChordal.exists_degree_le_treewidth [Finite V] [Nonempty V] {G : SimpleGraph V}
    [G.LocallyFinite] (hch : G.IsChordal) : ∃ v : V, G.degree v ≤ G.treewidth := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨v, -, hv⟩ := hch.exists_isSimplicial_degree_add_one_le_cliqueNum
  have hdeg_eq : G.degree v = @SimpleGraph.degree V G v (Subtype.fintype _) := by
    rw [← ncard_neighborSet, ← ncard_neighborSet]
  rw [hch.treewidth_eq_cliqueNum_sub_one]
  refine ⟨v, ?_⟩
  rw [hdeg_eq]
  omega

/-- Every nonempty finite simple graph `G` satisfying `G.HasTreewidthLe k` possesses a vertex
whose neighborhood has cardinality at most `k` (without requiring `G.LocallyFinite` or
`DecidableRel G.Adj`). -/
theorem HasTreewidthLe.exists_ncard_neighborSet_le [Finite V] [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} (h : G.HasTreewidthLe k) : ∃ v : V, (G.neighborSet v).ncard ≤ k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨G', hle, hch, hcl⟩ := hasTreewidthLe_iff_exists_isChordal_supergraph.mp h
  obtain ⟨v, hv⟩ := hch.exists_degree_le_treewidth
  have htw' : G'.treewidth ≤ k := by
    rw [hch.treewidth_eq_cliqueNum_sub_one]
    omega
  refine ⟨v, ?_⟩
  calc (G.neighborSet v).ncard
      ≤ (G'.neighborSet v).ncard := Set.ncard_le_ncard (fun _ hw ↦ hle hw) (Set.toFinite _)
    _ = G'.degree v := ncard_neighborSet G' v
    _ ≤ G'.treewidth := hv
    _ ≤ k := htw'

/-- Every nonempty finite simple graph `G` satisfying `G.HasTreewidthLe k` possesses a vertex of
degree at most `k`. -/
theorem HasTreewidthLe.exists_degree_le [Finite V] [Nonempty V] {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (h : G.HasTreewidthLe k) : ∃ v : V, G.degree v ≤ k := by
  obtain ⟨v, hv⟩ := h.exists_ncard_neighborSet_le
  exact ⟨v, by rwa [← ncard_neighborSet]⟩

/-- Every nonempty finite simple graph `G` possesses a vertex of degree at most `G.treewidth`. -/
theorem exists_degree_le_treewidth [Finite V] [Nonempty V] (G : SimpleGraph V)
    [G.LocallyFinite] : ∃ v : V, G.degree v ≤ G.treewidth :=
  G.hasTreewidthLe_treewidth.exists_degree_le

/-- Every simple graph `G` on an arbitrary vertex type `V` with `G.HasTreewidthLe k` is
`k`-subgraph-degenerate. -/
theorem HasTreewidthLe.isSubgraphDegenerate {G : SimpleGraph V} {k : ℕ}
    (h : G.HasTreewidthLe k) : G.IsSubgraphDegenerate k := by
  rw [isSubgraphDegenerate_iff]
  intro S hSfin hSne
  have _ : Finite S := hSfin
  have _ : Nonempty S := hSne.to_subtype
  obtain ⟨v, hv⟩ := (h.induce S).exists_ncard_neighborSet_le
  have himg : Subtype.val '' (G.induce S).neighborSet v = {w ∈ S | G.Adj v.1 w} := by
    ext w
    exact ⟨fun ⟨⟨_, hu⟩, hadj, rfl⟩ ↦ ⟨hu, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
  refine ⟨v.1, v.2, ?_⟩
  rwa [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Every finite simple graph `G` satisfying `G.HasTreewidthLe k` is `k`-degenerate. -/
theorem HasTreewidthLe.isDegenerate [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasTreewidthLe k) : G.IsDegenerate k :=
  h.isSubgraphDegenerate.isDegenerate

/-- Every simple graph `G` on an arbitrary vertex type `V` with `G.HasTreewidthLe k` satisfies
`G.degeneracy ≤ k`. -/
theorem HasTreewidthLe.degeneracy_le {G : SimpleGraph V} {k : ℕ}
    (h : G.HasTreewidthLe k) : G.degeneracy ≤ k :=
  h.isSubgraphDegenerate.degeneracy_le

/-- For every finite simple graph `G`, `G.degeneracy ≤ G.treewidth`. -/
theorem degeneracy_le_treewidth [Finite V] (G : SimpleGraph V) : G.degeneracy ≤ G.treewidth :=
  G.hasTreewidthLe_treewidth.degeneracy_le

end TreewidthDegeneracy

end SimpleGraph

namespace PaperLib.GraphMinor

/-- For every finite simple graph `G`, `G.minDegree ≤ G.treewidth`. -/
theorem minDegree_le_treewidth {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree ≤ G.treewidth :=
  (G.minDegree_le_degeneracy).trans G.degeneracy_le_treewidth

end PaperLib.GraphMinor

namespace SimpleGraph

/-! ### 2. Independent Set Size Lower Bounds -/

section IndependentSetLowerBounds

variable {V : Type*}

/-- Every `k`-colorable finite simple graph (`0 < k`) contains an independent set of cardinality
exactly `Nat.ceil ((Fintype.card V : ℝ) / k)`. -/
theorem Colorable.exists_isIndepSet_card_ge_ceil_div [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (hcol : G.Colorable k) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = Nat.ceil ((Fintype.card V : ℝ) / k) := by
  classical
  set m : ℕ := Nat.ceil ((Fintype.card V : ℝ) / k)
  by_cases hm : m = 0
  · exact ⟨∅, by simp [isIndepSet_iff], by simp [hm]⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hlt_real : ((m - 1 : ℕ) : ℝ) < (Fintype.card V : ℝ) / (k : ℝ) :=
      Nat.lt_ceil.mp (by omega)
    have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlt_mul_real : ((k * (m - 1) : ℕ) : ℝ) < (Fintype.card V : ℝ) := by
      rw [Nat.cast_mul, mul_comm]
      exact (lt_div_iff₀ hk_pos_real).mp hlt_real
    have hlt_nat : k * (m - 1) < Fintype.card V := by exact_mod_cast hlt_mul_real
    obtain ⟨c⟩ := hcol
    have hsum : ∑ i : Fin k, (Finset.univ.filter fun v : V ↦ c v = i).card = Fintype.card V := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := c) (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
    have hex : ∃ i : Fin k, m ≤ (Finset.univ.filter fun v : V ↦ c v = i).card := by
      by_contra! hall
      have hle_sum : ∑ _i : Fin k, (m - 1) ≥ Fintype.card V := by
        rw [← hsum]
        exact Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (hall i)
      simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle_sum
      omega
    obtain ⟨i, hi⟩ := hex
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hi
    refine ⟨S, fun u hu v hv _ hadj ↦ ?_, hScard⟩
    have hu' := Finset.mem_filter.mp (hSsub hu)
    have hv' := Finset.mem_filter.mp (hSsub hv)
    exact c.valid hadj (hu'.2.trans hv'.2.symm)

/-- Every `k`-colorable finite simple graph (`0 < k`) satisfies
`Nat.ceil ((Fintype.card V : ℝ) / k) ≤ G.indepNum`. -/
theorem Colorable.ceil_div_le_indepNum [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (hcol : G.Colorable k) :
    Nat.ceil ((Fintype.card V : ℝ) / k) ≤ G.indepNum := by
  obtain ⟨S, hSind, hScard⟩ := hcol.exists_isIndepSet_card_ge_ceil_div hk
  exact hScard ▸ hSind.card_le_indepNum

/-- Every finite `k`-subgraph-degenerate simple graph contains an independent set of cardinality
exactly `Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ))`. -/
theorem IsSubgraphDegenerate.exists_isIndepSet_card_ge_ceil_div [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hdeg : G.IsSubgraphDegenerate k) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      S.card = Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ)) :=
  hdeg.colorable_of_finite.exists_isIndepSet_card_ge_ceil_div (Nat.succ_pos k)

/-- Every finite `k`-degenerate simple graph contains an independent set of cardinality
exactly `Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ))`. -/
theorem IsDegenerate.exists_isIndepSet_card_ge_ceil_div [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hdeg : G.IsDegenerate k) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      S.card = Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ)) :=
  hdeg.colorable_of_finite.exists_isIndepSet_card_ge_ceil_div (Nat.succ_pos k)

/-- Every finite `k`-subgraph-degenerate simple graph satisfies
`Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ)) ≤ G.indepNum`. -/
theorem le_indepNum_of_isSubgraphDegenerate [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hdeg : G.IsSubgraphDegenerate k) :
    Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ)) ≤ G.indepNum :=
  hdeg.colorable_of_finite.ceil_div_le_indepNum (Nat.succ_pos k)

/-- Every finite `k`-degenerate simple graph satisfies
`Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ)) ≤ G.indepNum`. -/
theorem le_indepNum_of_isDegenerate [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hdeg : G.IsDegenerate k) :
    Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ)) ≤ G.indepNum :=
  hdeg.colorable_of_finite.ceil_div_le_indepNum (Nat.succ_pos k)

/-- Every finite simple graph `G` satisfies
`Nat.ceil ((Fintype.card V : ℝ) / (G.degeneracy + 1 : ℕ)) ≤ G.indepNum`. -/
theorem ceil_div_degeneracy_add_one_le_indepNum [Fintype V] (G : SimpleGraph V) :
    Nat.ceil ((Fintype.card V : ℝ) / (G.degeneracy + 1 : ℕ)) ≤ G.indepNum :=
  le_indepNum_of_isSubgraphDegenerate G.isSubgraphDegenerate_degeneracy_of_finite

/-- Every finite simple graph `G` with `G.HasTreewidthLe k` contains an independent set of
cardinality exactly `Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ))`. -/
theorem HasTreewidthLe.exists_isIndepSet_card_ge_ceil_div [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (htw : G.HasTreewidthLe k) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      S.card = Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ)) :=
  htw.isSubgraphDegenerate.exists_isIndepSet_card_ge_ceil_div

/-- Every finite simple graph `G` with `G.HasTreewidthLe k` satisfies
`Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ)) ≤ G.indepNum`. -/
theorem HasTreewidthLe.ceil_div_le_indepNum [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (htw : G.HasTreewidthLe k) :
    Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ)) ≤ G.indepNum :=
  le_indepNum_of_isSubgraphDegenerate htw.isSubgraphDegenerate

/-- Every finite simple graph `G` satisfies
`Nat.ceil ((Fintype.card V : ℝ) / (G.treewidth + 1 : ℕ)) ≤ G.indepNum`. -/
theorem ceil_div_treewidth_add_one_le_indepNum [Fintype V] (G : SimpleGraph V) :
    Nat.ceil ((Fintype.card V : ℝ) / (G.treewidth + 1 : ℕ)) ≤ G.indepNum :=
  G.hasTreewidthLe_treewidth.ceil_div_le_indepNum

/-- Every finite topologically planar simple graph contains an independent set of cardinality
exactly `Nat.ceil ((Fintype.card V : ℝ) / 6)`, proved under standard Lean axioms via Euler's
`5`-degeneracy bound. -/
theorem IsTopologicallyPlanar.exists_isIndepSet_card_ge_ceil_div [Fintype V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      S.card = Nat.ceil ((Fintype.card V : ℝ) / 6) := by
  simpa using hpl.isSubgraphDegenerate_five.exists_isIndepSet_card_ge_ceil_div

/-- Every finite topologically planar simple graph satisfies
`Nat.ceil ((Fintype.card V : ℝ) / 6) ≤ G.indepNum` under standard Lean axioms. -/
theorem IsTopologicallyPlanar.ceil_div_six_le_indepNum [Fintype V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) :
    Nat.ceil ((Fintype.card V : ℝ) / 6) ≤ G.indepNum := by
  simpa using le_indepNum_of_isSubgraphDegenerate hpl.isSubgraphDegenerate_five

end IndependentSetLowerBounds

/-! ### 3. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Exact independence number of the `4`-cycle `cycleGraph 4`: `(cycleGraph 4).indepNum = 2`. -/
theorem indepNum_cycleGraph_four : (cycleGraph 4).indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (cycleGraph 4).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    by_contra! hgt
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
    have h1 := hS.isIndepSet (hTS (by simp)) (hTS (by simp)) hab
    have h2 := hS.isIndepSet (hTS (by simp)) (hTS (by simp)) hac
    have h3 := hS.isIndepSet (hTS (by simp)) (hTS (by simp)) hbc
    clear hgt hTS hTcard S hS
    revert a b c hab hac hbc h1 h2 h3
    decide
  · have hind : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro x hx y hy hne hadj
      revert x y hx hy hne hadj
      decide
    simpa using hind.card_le_indepNum

/-- `[Nontrivial]` tight witness on `completeGraph (Fin 4)` ($K_4$): treewidth and degeneracy both
equal `3`, `K_4` satisfies `HasTreewidthLe 3` and `IsSubgraphDegenerate 3`, and its
independence number `1` matches `Nat.ceil ((Fintype.card (Fin 4) : ℝ) / 4)`. -/
theorem treewidthDegeneracy_witness_completeGraph_fin_four :
    (completeGraph (Fin 4)).HasTreewidthLe 3 ∧
      (completeGraph (Fin 4)).IsSubgraphDegenerate 3 ∧
      (completeGraph (Fin 4)).degeneracy = 3 ∧
      (completeGraph (Fin 4)).treewidth = 3 ∧
      (completeGraph (Fin 4)).indepNum = 1 ∧
      (completeGraph (Fin 4)).indepNum = Nat.ceil ((Fintype.card (Fin 4) : ℝ) / 4) := by
  have htw : (completeGraph (Fin 4)).treewidth = 3 := treewidth_completeGraph_fin 4
  have htw_le : (completeGraph (Fin 4)).HasTreewidthLe 3 :=
    treewidth_le_iff_hasTreewidthLe.mp htw.le
  have hdeg : (completeGraph (Fin 4)).degeneracy = 3 := by
    rw [completeGraph_eq_top, degeneracy_top_of_finite, Nat.card_fin]
  have hind : (completeGraph (Fin 4)).indepNum = 1 := by
    rw [completeGraph_eq_top, indepNum_top_of_nonempty]
  have hceil : Nat.ceil ((Fintype.card (Fin 4) : ℝ) / 4) = 1 := by
    rw [Fintype.card_fin]
    norm_num
  exact ⟨htw_le, htw_le.isSubgraphDegenerate, hdeg, htw, hind, hind.trans hceil.symm⟩

/-- `[Nontrivial]` non-chordal witness on `cycleGraph 4` ($C_4$): `C_4` satisfies
`HasTreewidthLe 2` and `IsSubgraphDegenerate 2` (with `degeneracy = treewidth = 2`) and has
`indepNum = 2 ≥ Nat.ceil ((Fintype.card (Fin 4) : ℝ) / 3)`. -/
theorem treewidthDegeneracy_witness_cycleGraph_four :
    (cycleGraph 4).HasTreewidthLe 2 ∧
      (cycleGraph 4).IsSubgraphDegenerate 2 ∧
      (cycleGraph 4).degeneracy = 2 ∧
      (cycleGraph 4).treewidth = 2 ∧
      (cycleGraph 4).indepNum = 2 ∧
      Nat.ceil ((Fintype.card (Fin 4) : ℝ) / 3) ≤ (cycleGraph 4).indepNum := by
  have htw : (cycleGraph 4).treewidth = 2 := treewidth_cycleGraph_four
  have htw_le : (cycleGraph 4).HasTreewidthLe 2 := treewidth_le_iff_hasTreewidthLe.mp htw.le
  have hsub : (cycleGraph 4).IsSubgraphDegenerate 2 := htw_le.isSubgraphDegenerate
  have hdeg : (cycleGraph 4).degeneracy = 2 :=
    (degeneracy_witness_cycleGraph_four).2.1
  have hceil : Nat.ceil ((Fintype.card (Fin 4) : ℝ) / 3) ≤ (cycleGraph 4).indepNum := by
    simpa using htw_le.ceil_div_le_indepNum
  exact ⟨htw_le, hsub, hdeg, htw, indepNum_cycleGraph_four, hceil⟩

/-- Sharpness witness on `completeGraph (Fin 5)` ($K_5$): `K_5` is neither
`3`-subgraph-degenerate nor of treewidth at most `3`. -/
theorem treewidthDegeneracy_sharpness_completeGraph_fin_five :
    ¬ (completeGraph (Fin 5)).IsSubgraphDegenerate 3 ∧
      ¬ (completeGraph (Fin 5)).HasTreewidthLe 3 := by
  have hdeg : (completeGraph (Fin 5)).degeneracy = 4 := by
    rw [completeGraph_eq_top, degeneracy_top_of_finite, Nat.card_fin]
  have hnot_sub : ¬ (completeGraph (Fin 5)).IsSubgraphDegenerate 3 := fun h ↦ by
    have := h.degeneracy_le
    omega
  exact ⟨hnot_sub, fun htw ↦ hnot_sub htw.isSubgraphDegenerate⟩

end Witnesses

end SimpleGraph
