module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.Domination.Tree
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.VertexSpan.Metric

import PaperLib.Combinatorics.SimpleGraph.TreeGluing
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Tree Domination, Support Vertices, and Half-Order Coronas

Reusable combinatorics for domination in trees and connected graphs on canonical `Mathlib`
`SimpleGraph` carriers: spanning-tree domination preservation, support-vertex inclusion in
minimum dominating sets (with the $P_2$ sharpness witness), pairwise distance and neighbor-surplus
bounds, Ore's bound $\gamma(G) \le |V|/2$, the Payan–Xuong / Fink–Jacobson–Kinch–Roberts
characterization $\gamma(T) = |V|/2 \iff T \cong H \circ K_1$, edge-subdivision and leaf-deletion
bounds, and closed-neighborhood disjointness at distance $\ge 3$ (building on vertex and
leaf-deletion bounds from `PaperLib.Combinatorics.Domination.Tree`).

## Main declarations

- **Spanning-tree domination**: `SimpleGraph.dominationNumber_anti_of_le`,
  `SimpleGraph.Connected.exists_isTree_le_isDominatingSet`,
  `SimpleGraph.Connected.exists_isTree_le_dominationNumber_eq`.
- **Support-vertex inclusion and distance**:
  `SimpleGraph.IsTree.exists_isDominatingSet_card_eq_and_forall_adj_degree_eq_one`,
  `SimpleGraph.not_exists_minDominatingSet_forall_adj_degree_eq_one_pathGraph_two`.
- **Pairwise distance, surplus, and Ore bound**: `SimpleGraph.minPairwiseDist`,
  `SimpleGraph.minPairwiseDist_def`, `SimpleGraph.minPairwiseDist_le_iff`,
  `SimpleGraph.le_minPairwiseDist_iff`,
  `SimpleGraph.Connected.exists_ne_dist_le_three_of_isDominatingSet`,
  `SimpleGraph.Connected.minPairwiseDist_le_three`,
  `SimpleGraph.not_forall_exists_ne_dist_le_three_of_isDominatingSet`,
  `SimpleGraph.exists_three_le_card_neighborFinset_sdiff_of_three_mul_lt`,
  `SimpleGraph.Connected.two_mul_dominationNumber_le_card`.
- **Coronas and half-order trees**: `SimpleGraph.dominationNumber_coronaK1`,
  `SimpleGraph.IsTree.dominationNumber_eq_half_iff`.
- **Subdivision bounds and disjoint neighborhoods**:
  `SimpleGraph.dominationNumber_le_dominationNumber_subdivideEdge`,
  `SimpleGraph.dominationNumber_subdivideEdge_le_add_one`,
  `SimpleGraph.dominationNumber_subdivideEdge_eq_of_mem`,
  `SimpleGraph.dominationNumber_subdivideEdge_eq_of_mem_of_adj_mem`,
  `SimpleGraph.not_dominationNumber_subdivideEdge_eq_pathGraph_three`,
  `SimpleGraph.IsTree.pairwise_disjoint_closedNeighborSet_of_three_le_dist`,
  `SimpleGraph.IsTree.pairwise_disjoint_closedNeighborFinset_of_three_le_dist`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Spanning-Tree Domination Preservation -/

section SpanningTree

variable {V : Type*}

/-- Adding edges cannot increase the domination number: if `H ≤ G`, then
`G.dominationNumber ≤ H.dominationNumber`. -/
theorem dominationNumber_anti_of_le [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    G.dominationNumber ≤ H.dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
  exact hcard ▸ G.dominationNumber_le_of_isDominatingSet (hD.of_le hHG)

/-- Every connected graph `G` with a dominating set `D` admits a spanning tree `T ≤ G` for which
`D` remains dominating. -/
theorem Connected.exists_isTree_le_isDominatingSet {G : SimpleGraph V} (hG : G.Connected)
    {D : Set V} (hD : G.IsDominatingSet D) : ∃ T ≤ G, T.IsTree ∧ T.IsDominatingSet D := by
  classical
  have hchoice : ∀ u : V, u ∉ D → ∃ v ∈ D, G.Adj u v :=
    fun u hu ↦ (isDominatingSet_iff.mp hD u).resolve_left hu
  let par : V → V := fun u ↦ if hu : u ∉ D then (hchoice u hu).choose else u
  have hpar_mem : ∀ {u : V} (hu : u ∉ D), par u ∈ D := fun hu ↦ by
    dsimp [par]; rw [dite_eq_left hu]; exact (hchoice _ hu).choose_spec.1
  have hpar_adj : ∀ {u : V} (hu : u ∉ D), G.Adj u (par u) := fun hu ↦ by
    dsimp [par]; rw [dite_eq_left hu]; exact (hchoice _ hu).choose_spec.2
  let F : SimpleGraph V :=
    { Adj := fun x y ↦ (x ∉ D ∧ y = par x) ∨ (y ∉ D ∧ x = par y)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ h.elim (fun ⟨hx, e⟩ ↦ hx (e ▸ hpar_mem hx))
        (fun ⟨hx, e⟩ ↦ hx (e.symm ▸ hpar_mem hx))⟩ }
  have hFG : F ≤ G := by
    rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩); · exact hpar_adj hx
    · exact (hpar_adj hy).symm
  have hF_acyc : F.IsAcyclic := by
    refine isAcyclic_of_forall_adj_le_eq (fun v ↦ if v ∈ D then (0 : ℕ) else 1) ?_
    intro v u w hvu hvw hu _
    by_cases hvD : v ∈ D
    · simp only [hvD, ↓reduceIte] at hu
      have huD : u ∈ D := by by_contra h; simp [h] at hu
      exact hvu.elim (fun ⟨h, _⟩ ↦ (h hvD).elim) (fun ⟨h, _⟩ ↦ (h huD).elim)
    · rcases hvu with ⟨_, rfl⟩ | ⟨huD, heq⟩
      · exact hvw.elim (fun ⟨_, h⟩ ↦ h.symm) (fun ⟨hwD, h⟩ ↦ (hvD (h ▸ hpar_mem hwD)).elim)
      · exact (hvD (heq ▸ hpar_mem huD)).elim
  obtain ⟨T, hFT, hTG, hTtree⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hFG hF_acyc
  exact ⟨T, hTG, hTtree,
    (isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦
      ⟨par u, hpar_mem hu, Or.inl ⟨hu, rfl⟩⟩).of_le hFT⟩

/-- For any connected finite graph `G` and minimum dominating finset `D`, there is a spanning tree
`T ≤ G` dominated by `D` with `T.dominationNumber = G.dominationNumber`. -/
theorem Connected.exists_isTree_le_dominationNumber_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {D : Finset V} (hD : G.IsDominatingSet (D : Set V))
    (hcard : D.card = G.dominationNumber) :
    ∃ T ≤ G, T.IsTree ∧ T.IsDominatingSet (D : Set V) ∧
      T.dominationNumber = G.dominationNumber := by
  obtain ⟨T, hTG, hTtree, hTD⟩ := hG.exists_isTree_le_isDominatingSet hD
  exact ⟨T, hTG, hTtree, hTD, le_antisymm
    ((T.dominationNumber_le_of_isDominatingSet hTD).trans_eq hcard)
    (dominationNumber_anti_of_le hTG)⟩

end SpanningTree

/-! ### 2. Support Vertices and Minimum Dominating Sets -/

section SupportVertices

variable {V : Type*}

private lemma two_le_degree_of_adj_degree_eq_one [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {u v : V}
    (hv : T.degree v = 1) (huv : T.Adj u v) : 2 ≤ T.degree u := by
  classical
  have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair huv.ne, Finset.card_univ]; exact hcard
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u w
  have hp_ne : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hw.1)
  have hsnd_ne : p.snd ≠ v := fun hEq ↦ by
    have h2 : 2 ≤ p.length := by
      by_contra hlt2
      have hlen1 : p.length = 1 := by have := Walk.not_nil_iff_lt_length.mp hp_ne; omega
      exact hw.2 (hEq.symm.trans (hlen1 ▸ Walk.getVert_length p : p.getVert 1 = w)).symm
    have htail_ne : ¬p.tail.Nil := by
      rw [Walk.not_nil_iff_lt_length]; have := p.length_tail_add_one hp_ne; omega
    have hdeg1 : (T.neighborFinset v).card ≤ 1 := by rw [card_neighborFinset_eq_degree, hv]
    have htu : p.tail.snd = u := Finset.card_le_one.mp hdeg1 p.tail.snd
      ((T.mem_neighborFinset v _).mpr (hEq ▸ p.tail.adj_snd htail_ne))
      u ((T.mem_neighborFinset v u).mpr huv.symm)
    have hg2 : p.getVert 2 = p.tail.snd := by
      cases p with | nil => exact (hp_ne .nil).elim | cons _ q => simp [Walk.snd]
    have h02 : (0 : ℕ) = 2 := hp.getVert_injOn (by simp) (by simpa using h2)
      (by rw [Walk.getVert_zero, hg2, htu])
    omega
  have hsub : {v, p.snd} ⊆ T.neighborFinset u := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with hzv | hz
    · rw [hzv]; exact (T.mem_neighborFinset u v).mpr huv
    · rw [Finset.mem_singleton.mp hz]; exact (T.mem_neighborFinset u p.snd).mpr (p.adj_snd hp_ne)
  exact (Finset.card_pair hsnd_ne.symm).symm.trans_le
    ((Finset.card_le_card hsub).trans_eq (T.card_neighborFinset_eq_degree u))

/-- Every finite tree on `|V| ≠ 2` vertices admits a minimum dominating finset containing all
support vertices (every vertex adjacent to a degree-`1` leaf). -/
theorem IsTree.exists_isDominatingSet_card_eq_and_forall_adj_degree_eq_one
    [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hcard : Fintype.card V ≠ 2) :
    ∃ D : Finset V, T.IsDominatingSet (D : Set V) ∧ D.card = T.dominationNumber ∧
      ∀ u v : V, T.degree v = 1 → T.Adj u v → u ∈ D := by
  classical
  by_cases hV : Fintype.card V ≤ 1
  · obtain ⟨D, hD, hDc⟩ := T.exists_isDominatingSet_card_eq_dominationNumber
    refine ⟨D, hD, hDc, fun u v _ huv ↦ ?_⟩
    have : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv.ne⟩; omega
  · have h3 : 3 ≤ Fintype.card V := by omega
    let S : Finset V := Finset.univ.filter fun u ↦ ∃ v, T.degree v = 1 ∧ T.Adj u v
    obtain ⟨D₀, hD₀, hD₀c⟩ := T.exists_isDominatingSet_card_eq_dominationNumber
    obtain ⟨D, hDm, hDmax⟩ := (T.dominatingSetsOfCard T.dominationNumber).exists_max_image
      (fun A ↦ (A ∩ S).card) ⟨D₀, (T.mem_dominatingSetsOfCard _ D₀).mpr ⟨hD₀, hD₀c⟩⟩
    obtain ⟨hDdom, hDcard⟩ := (T.mem_dominatingSetsOfCard _ D).mp hDm
    refine ⟨D, hDdom, hDcard, fun u v hv_deg huv ↦ ?_⟩
    have hu_supp : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv_deg, huv⟩
    by_contra huD
    have hvS : v ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨w, hw_deg, hvw⟩
      have := two_le_degree_of_adj_degree_eq_one hT h3 hw_deg hvw; omega
    have hvD : v ∈ D := by
      by_contra hvD
      obtain ⟨z, hzD, hvz⟩ := (isDominatingSet_iff.mp hDdom v).resolve_left hvD
      have hle1 : (T.neighborFinset v).card ≤ 1 := by rw [card_neighborFinset_eq_degree, hv_deg]
      exact huD (Finset.card_le_one.mp hle1 z ((T.mem_neighborFinset v z).mpr hvz)
        u ((T.mem_neighborFinset v u).mpr huv.symm) ▸ hzD)
    let D' : Finset V := insert u (D.erase v)
    have hD'dom : T.IsDominatingSet (D' : Set V) :=
      isDominatingSet_iff.mpr fun w ↦ or_iff_not_imp_left.mpr fun hw ↦ by
      simp only [D', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
        Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, not_or, not_and, not_not] at hw
      by_cases hwv : w = v
      · exact ⟨u, by simp [D'], hwv ▸ huv.symm⟩
      · obtain ⟨z, hzD, hwz⟩ :=
          (isDominatingSet_iff.mp hDdom w).resolve_left fun hmem ↦ hwv (hw.2 hmem)
        have hzv : z ≠ v := fun h ↦ by
          have hle1 : (T.neighborFinset v).card ≤ 1 := by rw [card_neighborFinset_eq_degree, hv_deg]
          exact hw.1 (Finset.card_le_one.mp hle1 w ((T.mem_neighborFinset v w).mpr (h ▸ hwz.symm))
            u ((T.mem_neighborFinset v u).mpr huv.symm))
        exact ⟨z, by simp [D', Finset.mem_coe.mp hzD, hzv], hwz⟩
    have hD'card : D'.card = T.dominationNumber := by
      rw [Finset.card_insert_of_notMem fun h ↦ huD (Finset.mem_of_mem_erase h),
        Finset.card_erase_of_mem hvD]
      have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨v, hvD⟩; omega
    have hinter : D' ∩ S = insert u (D ∩ S) := by
      ext x; simp only [D', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨h, hxS⟩ ↦ h.elim Or.inl fun ⟨_, hxD⟩ ↦ Or.inr ⟨hxD, hxS⟩,
        fun h ↦ h.elim (fun hxu ↦ ⟨Or.inl hxu, hxu ▸ hu_supp⟩)
          fun ⟨hxD, hxS⟩ ↦ ⟨Or.inr ⟨fun e ↦ hvS (e ▸ hxS), hxD⟩, hxS⟩⟩
    have hgt : (D ∩ S).card < (D' ∩ S).card := by
      rw [hinter, Finset.card_insert_of_notMem fun h ↦ huD (Finset.mem_inter.mp h).1]
      exact Nat.lt_succ_self _
    exact (Nat.not_lt_of_ge (hDmax D' ((T.mem_dominatingSetsOfCard _ D').mpr
      ⟨hD'dom, hD'card⟩))) hgt

/-- Sharpness witness for support-vertex inclusion: on `pathGraph 2` ($P_2$), both vertices are
adjacent to a degree-`1` leaf while the domination number is `1`, so no minimum dominating finset
contains all support vertices. -/
theorem not_exists_minDominatingSet_forall_adj_degree_eq_one_pathGraph_two :
    ¬ ∃ D : Finset (Fin 2), (pathGraph 2).IsDominatingSet (D : Set (Fin 2)) ∧
      D.card = (pathGraph 2).dominationNumber ∧
      ∀ u v : Fin 2, (pathGraph 2).degree v = 1 → (pathGraph 2).Adj u v → u ∈ D := by
  rintro ⟨D, _, hcard, hsupp⟩
  have hpair : ({0, 1} : Finset (Fin 2)) ⊆ D := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hsupp 0 1 (by decide) (by decide)
    · rw [Finset.mem_singleton.mp hx]; exact hsupp 1 0 (by decide) (by decide)
  have hle : 2 ≤ D.card :=
    (Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)).symm.trans_le (Finset.card_le_card hpair)
  have hdom : (pathGraph 2).dominationNumber = 1 := by
    rw [pathGraph_two_eq_top, dominationNumber_top_fin_two]
  omega

end SupportVertices

/-! ### 3. Pairwise Distance, Neighbor Surplus, Path Domination, and Ore Bound -/

section DistanceSurplusPathOre

variable {V : Type*}

/-- The minimum graph distance between distinct vertices of a finset `D` (`0` when `D.card ≤ 1`). -/
noncomputable def minPairwiseDist (G : SimpleGraph V) (D : Finset V) : ℕ :=
  sInf {d : ℕ | ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ G.dist u v = d}

lemma minPairwiseDist_def (G : SimpleGraph V) (D : Finset V) :
    G.minPairwiseDist D = sInf {d : ℕ | ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ G.dist u v = d} := rfl

private lemma nonempty_pairwiseDist_set {G : SimpleGraph V} {D : Finset V} (hcard : 2 ≤ D.card) :
    {d : ℕ | ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ G.dist u v = d}.Nonempty := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
  exact ⟨G.dist u v, u, hu, v, hv, huv, rfl⟩

/-- When `2 ≤ D.card`, `G.minPairwiseDist D ≤ k` iff some distinct pair in `D` has distance
`≤ k`. -/
theorem minPairwiseDist_le_iff {G : SimpleGraph V} {D : Finset V} (hcard : 2 ≤ D.card) (k : ℕ) :
    G.minPairwiseDist D ≤ k ↔ ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ G.dist u v ≤ k := by
  refine ⟨fun hle ↦ ?_, fun ⟨u, hu, v, hv, huv, hdist⟩ ↦
    le_trans (Nat.sInf_le ⟨u, hu, v, hv, huv, rfl⟩) hdist⟩
  obtain ⟨u, hu, v, hv, huv, hdist⟩ := Nat.sInf_mem (nonempty_pairwiseDist_set (G := G) hcard)
  exact ⟨u, hu, v, hv, huv, hdist.symm ▸ hle⟩

/-- When `2 ≤ D.card`, `k ≤ G.minPairwiseDist D` iff every distinct pair in `D` has distance
`≥ k`. -/
theorem le_minPairwiseDist_iff {G : SimpleGraph V} {D : Finset V} (hcard : 2 ≤ D.card) (k : ℕ) :
    k ≤ G.minPairwiseDist D ↔ ∀ u ∈ D, ∀ v ∈ D, u ≠ v → k ≤ G.dist u v := by
  refine ⟨fun hle u hu v hv huv ↦ le_trans hle (Nat.sInf_le ⟨u, hu, v, hv, huv, rfl⟩),
    fun hall ↦ ?_⟩
  obtain ⟨u, hu, v, hv, huv, hdist⟩ := Nat.sInf_mem (nonempty_pairwiseDist_set (G := G) hcard)
  exact (hall u hu v hv huv).trans_eq hdist

/-- In any connected graph `G`, every dominating finset `D` with `2 ≤ D.card` contains two
distinct vertices at distance at most `3`. -/
theorem Connected.exists_ne_dist_le_three_of_isDominatingSet {G : SimpleGraph V}
    (hG : G.Connected) {D : Finset V} (hD : G.IsDominatingSet (D : Set V))
    (hcard : 2 ≤ D.card) : ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ G.dist u v ≤ 3 := by
  by_contra hno
  push Not at hno
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
  have h4 : 4 ≤ G.dist u v := hno u hu v hv huv
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  let w : V := p.getVert 2
  have hdist_uw : G.dist u w ≤ 2 :=
    (dist_le (p.take 2)).trans (by rw [p.take_length 2]; exact min_le_left 2 p.length)
  have hdist_wv : G.dist w v ≤ G.dist u v - 2 :=
    (dist_le (p.drop 2)).trans (by rw [p.drop_length 2, hp])
  have hwu : w ≠ u := fun hwu ↦ by rw [hwu] at hdist_wv; omega
  have hwD : w ∉ D := fun hwD ↦ by have := hno u hu w hwD hwu.symm; omega
  obtain ⟨z, hzD, hwz⟩ := (isDominatingSet_iff.mp hD w).resolve_left hwD
  have hdist_wz : G.dist w z = 1 := dist_eq_one_iff_adj.mpr hwz
  have hzu : z ≠ u := fun hzu ↦ by
    have h1 : G.dist u w = 1 := dist_eq_one_iff_adj.mpr (hzu ▸ hwz).symm
    have htri := hG.dist_triangle (u := u) (v := w) (w := v); omega
  have htri_uz := hG.dist_triangle (u := u) (v := w) (w := z)
  have := hno u hu z hzD hzu.symm; omega

/-- In any connected graph `G`, every dominating finset `D` with `2 ≤ D.card` satisfies
`G.minPairwiseDist D ≤ 3`. -/
theorem Connected.minPairwiseDist_le_three {G : SimpleGraph V} (hG : G.Connected)
    {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) (hcard : 2 ≤ D.card) :
    G.minPairwiseDist D ≤ 3 :=
  (minPairwiseDist_le_iff hcard 3).mpr (hG.exists_ne_dist_le_three_of_isDominatingSet hD hcard)

/-- Sharpness witness for `Connected.exists_ne_dist_le_three_of_isDominatingSet`: without
`2 ≤ D.card`, the star graph $S_4$ with minimum dominating set `{0}` (`dominationNumber = 1`)
contains no pair of distinct vertices in `D`. -/
theorem not_forall_exists_ne_dist_le_three_of_isDominatingSet.{u} :
    ¬ ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {D : Finset V},
      G.Connected → G.IsDominatingSet (D : Set V) → D.card = G.dominationNumber →
      ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ G.dist u v ≤ 3 := by
  intro hall
  let c : ULift.{u} (Fin 4) := ULift.up 0
  let S₄ : SimpleGraph (ULift.{u} (Fin 4)) := starGraph c
  have hreach : ∀ x : ULift.{u} (Fin 4), S₄.Reachable x c := fun x ↦
    if h : x = c then h ▸ .refl _ else Adj.reachable (starGraph_adj.mpr ⟨h, Or.inr rfl⟩)
  have hconn : S₄.Connected :=
    (connected_iff S₄).mpr ⟨fun x y ↦ (hreach x).trans (hreach y).symm, ⟨c⟩⟩
  have hdom : S₄.IsDominatingSet (({c} : Finset (ULift.{u} (Fin 4))) : Set _) :=
    isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦
    ⟨c, Finset.mem_coe.mpr (Finset.mem_singleton_self c),
      starGraph_adj.mpr ⟨fun h ↦ hx (by simp [h]), Or.inr rfl⟩⟩
  have hcard : ({c} : Finset (ULift.{u} (Fin 4))).card = S₄.dominationNumber := by
    rw [Finset.card_singleton, dominationNumber_starGraph]
  obtain ⟨u, hu, v, hv, huv, _⟩ := hall hconn hdom hcard
  simp_all

/-- If `D` is a minimum dominating finset of `G` and `3 * G.dominationNumber < Fintype.card V`,
then some vertex `v ∈ D` has at least `3` neighbors outside `D`. -/
theorem exists_three_le_card_neighborFinset_sdiff_of_three_mul_lt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) (hcard : D.card = G.dominationNumber)
    (hlt : 3 * G.dominationNumber < Fintype.card V) :
    ∃ v ∈ D, 3 ≤ (G.neighborFinset v \ D).card := by
  by_contra hno
  push Not at hno
  have hsub : Finset.univ \ D ⊆ D.biUnion fun v ↦ G.neighborFinset v \ D := fun u hu ↦ by
    rw [Finset.mem_sdiff] at hu
    obtain ⟨v, hvD, huv⟩ := (isDominatingSet_iff.mp hD u).resolve_left hu.2
    exact Finset.mem_biUnion.mpr ⟨v, hvD, Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset v u).mpr huv.symm, hu.2⟩⟩
  have hcard_sdiff : (Finset.univ \ D).card ≤ 2 * D.card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le |>.trans
      (Finset.sum_le_sum fun v hv ↦ Nat.lt_succ_iff.mp (hno v hv)) |>.trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hcomp : (Finset.univ \ D).card + D.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D), Finset.card_univ]
  omega

/-- Ore's domination bound: every finite connected graph `G` on `2 ≤ |V|` vertices satisfies
`2 * G.dominationNumber ≤ Fintype.card V`. -/
theorem Connected.two_mul_dominationNumber_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    2 * G.dominationNumber ≤ Fintype.card V := by
  classical
  obtain ⟨T, hTG, hTtree⟩ := hG.exists_isTree_le
  let c : T.Coloring (Fin 2) := hTtree.coloringTwo
  let A : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let B : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have hadj_of_ne : ∀ u : V, ∃ w : V, T.Adj u w := fun u ↦ by
    obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card hcard u
    obtain ⟨p, _⟩ := hTtree.connected.exists_isPath u v
    exact ⟨p.snd, p.adj_snd (Walk.not_nil_of_ne hv.symm)⟩
  have hDom : ∀ k : Fin 2, T.IsDominatingSet ((Finset.univ.filter fun v ↦ c v = k) : Set V) :=
    fun k ↦ isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ by
      obtain ⟨w, huw⟩ := hadj_of_ne u
      have hcu : c u ≠ k := by simpa using hu
      have hne : c u ≠ c w := c.valid huw
      have hcw : c w = k := by fin_cases k <;> omega
      exact ⟨w, by simpa using hcw, huw⟩
  have hGA : G.dominationNumber ≤ A.card :=
    G.dominationNumber_le_of_isDominatingSet ((hDom 0).of_le hTG)
  have hGB : G.dominationNumber ≤ B.card :=
    G.dominationNumber_le_of_isDominatingSet ((hDom 1).of_le hTG)
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : c v = 0
    · exact Or.inl h0
    · refine Or.inr (Fin.ext ?_)
      have hlt2 := (c v).isLt; have hv0 : (c v).val ≠ 0 := fun h ↦ h0 (Fin.ext h); omega
  have hsum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  omega

end DistanceSurplusPathOre

/-! ### 4. Unit-Leaf Corona Domination and Half-Order Trees -/

section CoronaAndHalfOrder

variable {V : Type*}

/-- The domination number of the unit-leaf corona `G.coronaK1` equals `Fintype.card V`. -/
theorem dominationNumber_coronaK1 [Fintype V] (G : SimpleGraph V) :
    G.coronaK1.dominationNumber = Fintype.card V := by
  classical
  refine le_antisymm ?_ ?_
  · let D : Finset (V ⊕ V) := Finset.univ.image Sum.inl
    have hD : G.coronaK1.IsDominatingSet (D : Set (V ⊕ V)) := by
      rw [isDominatingSet_iff]
      rintro (a | a)
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      · exact Or.inr ⟨.inl a, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ a)),
          (coronaK1_adj_inr_inl G a a).mpr rfl⟩
    exact (G.coronaK1.dominationNumber_le_of_isDominatingSet hD).trans_eq
      (by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ])
  · obtain ⟨D, hD, hcard⟩ := G.coronaK1.exists_isDominatingSet_card_eq_dominationNumber
    have hcov : ∀ v : V, Sum.inl v ∈ D ∨ Sum.inr v ∈ D := fun v ↦ by
      by_cases hr : Sum.inr v ∈ D
      · exact Or.inr hr
      · obtain ⟨a | a, hzD, hadj⟩ := (isDominatingSet_iff.mp hD (Sum.inr v)).resolve_left hr
        · rw [coronaK1_adj_inr_inl] at hadj; exact Or.inl (hadj ▸ Finset.mem_coe.mp hzD)
        · exact (not_coronaK1_adj_inr_inr G v a hadj).elim
    let f : V → D := fun v ↦
      if h : Sum.inl v ∈ D then ⟨Sum.inl v, h⟩ else ⟨Sum.inr v, (hcov v).resolve_left h⟩
    have hf : Function.Injective f := fun v₁ v₂ heq ↦ by
      have hproj : ∀ v : V, Sum.elim id id (f v).1 = v := fun v ↦ by dsimp [f]; split_ifs <;> rfl
      simpa [hproj] using congrArg (fun x : D ↦ Sum.elim id id x.1) heq
    exact (Fintype.card_le_of_injective f hf).trans_eq (by rw [Fintype.card_coe, hcard])

private def optionEquivFinSucc (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun | none => Fin.last n | some i => i.castSucc
  invFun := Fin.lastCases none some
  left_inv | none => by simp | some _ => by simp
  right_inv := Fin.lastCases (by simp) (fun _ ↦ by simp)

private lemma exists_isTree_coronaK1_iso_two [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 2) :
    ∃ H : SimpleGraph (Fin 1), H.IsTree ∧ Nonempty (T ≃g H.coronaK1) := by
  classical
  obtain ⟨a⟩ := hT.connected.nonempty
  obtain ⟨b, hba⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) a
  have hab_or : ∀ x : V, x = a ∨ x = b := fun x ↦ by
    have huniv : ({a, b} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card {a, b} (by rw [Finset.card_pair hba.symm, hcard])
    simpa using (huniv ▸ Finset.mem_univ x : x ∈ ({a, b} : Finset V))
  have hadj : T.Adj a b := by
    obtain ⟨p, _⟩ := hT.connected.exists_isPath a b
    have hs := p.adj_snd (Walk.not_nil_of_ne hba.symm)
    rcases hab_or p.snd with hsa | hsb
    · exact (hs.ne hsa.symm).elim
    · exact hsb ▸ hs
  exact ⟨⊥, IsTree.of_subsingleton, ⟨{
    toFun := fun x ↦ if x = a then .inl 0 else .inr 0
    invFun := fun | .inl _ => a | .inr _ => b
    left_inv := fun x ↦ by rcases hab_or x with rfl | rfl <;> simp [hba]
    right_inv := fun
      | .inl i => by obtain rfl := Subsingleton.elim i 0; simp
      | .inr i => by obtain rfl := Subsingleton.elim i 0; simp [hba]
    map_rel_iff' := fun {x y} ↦ by
      rcases hab_or x with rfl | rfl <;> rcases hab_or y with rfl | rfl <;>
        simp [hba, hadj, hadj.symm] }⟩⟩

private lemma three_le_length_of_max_isPath [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV4 : 4 ≤ Fintype.card V) (hdom2 : 2 ≤ T.dominationNumber)
    {a b : V} {p : T.Walk a b} (hp : p.IsPath)
    (hmax : ∀ u v : V, ∀ q : T.Walk u v, q.IsPath → q.length ≤ p.length) : 3 ≤ p.length := by
  classical
  by_contra hlt3
  rcases Nat.eq_zero_or_pos p.length with hlen0 | hlen_pos
  · obtain ⟨x, hxa⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) a
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath a x
    have hqlen := hmax a x q hq
    have hq_pos : 0 < q.length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (Ne.symm hxa))
    omega
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlen_pos) with hlen1 | hlen2
    · have hp1 : p.length = 1 := by omega
      have hab : a ≠ b := hp.nil_iff_eq.not.mp (Walk.not_nil_iff_lt_length.mpr (by omega))
      obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({a, b} : Finset V)) (t := Finset.univ)
        (by have := Finset.card_le_two (a := a) (b := b); rw [Finset.card_univ]; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      obtain ⟨q, hq⟩ := hT.connected.exists_isPath a x
      by_cases hbq : b ∈ q.support
      · have hqn : ¬q.Nil := Walk.not_nil_of_ne (Ne.symm hx.1)
        have hq2 : 2 ≤ q.length := by
          by_contra hqlt
          have hq1 : q.length = 1 := by have := Walk.not_nil_iff_lt_length.mp hqn; omega
          have hqsupp : q.support = [a, x] := by
            cases q with
            | nil => exact (hqn .nil).elim
            | cons _ r => cases r with | nil => simp | cons _ _ => simp at hq1
          rw [hqsupp, List.mem_cons, List.mem_singleton] at hbq
          exact hbq.elim (fun h ↦ hab h.symm) (fun h ↦ hx.2 h.symm)
        have := hmax a x q hq; omega
      · have hba_adj : T.Adj b a := by
          have hsnd : p.snd = b := by change p.getVert 1 = b; rw [← hp1, Walk.getVert_length]
          exact (hsnd ▸ p.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))).symm
        have hqlen := hmax b x (Walk.cons hba_adj q) ((Walk.cons_isPath_iff _ _).mpr ⟨hq, hbq⟩)
        have hq_pos : 0 < q.length :=
          Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (Ne.symm hx.1))
        rw [Walk.length_cons] at hqlen; omega
    · have hp2 : p.length = 2 := by omega
      let c : V := p.getVert 1
      have hc_adj : ∀ z : V, z ≠ c → T.Adj c z := fun z hzc ↦ by
        obtain ⟨q, hq⟩ := hT.connected.exists_isPath c z
        by_cases hq1 : q.length ≤ 1
        · have hq_pos : 0 < q.length :=
            Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hzc.symm)
          have hsnd : q.snd = z := by
            change q.getVert 1 = z; rw [← show q.length = 1 by omega, Walk.getVert_length]
          exact hsnd ▸ q.adj_snd (Walk.not_nil_of_ne hzc.symm)
        · have h02 : p.getVert 0 ≠ p.getVert 2 := fun heq ↦ by
            have : (0 : ℕ) = 2 := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
              (by simp only [Set.mem_ofPred_eq]; omega) heq
            omega
          obtain ⟨u₀, hu₀c, hu₀_snd⟩ : ∃ u₀ : V, T.Adj u₀ c ∧ u₀ ≠ q.snd :=
            if h0q : p.getVert 0 = q.snd then ⟨p.getVert 2, (p.adj_getVert_succ (by omega)).symm,
              h0q ▸ h02.symm⟩
            else ⟨p.getVert 0, p.adj_getVert_succ (by omega), h0q⟩
          have hu₀_not : u₀ ∉ q.support := fun hmem ↦ by
            obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
            have hj0 : j ≠ 0 := by
              rintro rfl; rw [Walk.getVert_zero] at hj_eq; exact hu₀c.ne hj_eq.symm
            have hj1 : j ≠ 1 := by rintro rfl; exact hu₀_snd hj_eq.symm
            have hnot := hT.isAcyclic.not_adj_getVert_of_add_one_lt hq (i := 0) (j := j)
              (by omega) hj_le
            rw [Walk.getVert_zero, hj_eq] at hnot; exact hnot hu₀c.symm
          have hqlen := hmax u₀ z (Walk.cons hu₀c q)
            ((Walk.cons_isPath_iff _ _).mpr ⟨hq, hu₀_not⟩)
          rw [Walk.length_cons] at hqlen; omega
      have hdom1 : T.dominationNumber ≤ 1 :=
        (T.dominationNumber_le_of_isDominatingSet (S := {c})
          (isDominatingSet_iff.mpr fun z ↦ or_iff_not_imp_left.mpr fun hz ↦
            ⟨c, Finset.mem_singleton_self c, (hc_adj z (by simpa using hz)).symm⟩)).trans_eq
          (Finset.card_singleton c)
      omega

private lemma forall_adj_eq_of_adj_second_ne {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {p : T.Walk a b} (hp : p.IsPath) (hp3 : 3 ≤ p.length)
    (hmax : ∀ u v : V, ∀ q : T.Walk u v, q.IsPath → q.length ≤ p.length)
    {w : V} (hw : T.Adj (p.getVert 1) w) (hwv2 : w ≠ p.getVert 2) :
    ∀ z : V, T.Adj w z → z = p.getVert 1 := fun z hwz ↦ by
  have hw_not_drop : w ∉ (p.drop 1).support := fun hmem ↦ by
    obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    rw [p.drop_getVert] at hj_eq; rw [p.drop_length] at hj_le
    have hj0 : j ≠ 0 := by rintro rfl; exact hw.ne hj_eq
    have hj1 : j ≠ 1 := by rintro rfl; exact hwv2 hj_eq.symm
    exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hp (i := 1) (j := 1 + j)
      (by omega) (by omega) (hj_eq.symm ▸ hw)
  let qw : T.Walk w b := Walk.cons hw.symm (p.drop 1)
  have hqw_path : qw.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hp.drop 1, hw_not_drop⟩
  have hqw_len : qw.length = p.length := by dsimp [qw]; rw [Walk.drop_length]; omega
  by_contra hzv1
  have hz_not : z ∉ qw.support := fun hmem ↦ by
    obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    have hj0 : j ≠ 0 := by rintro rfl; exact hwz.ne hj_eq
    have hj1 : j ≠ 1 := by
      rintro rfl
      exact hzv1 (hj_eq.symm.trans (by dsimp [qw]; rw [Walk.drop_getVert, Nat.add_zero]))
    have hnot := hT.isAcyclic.not_adj_getVert_of_add_one_lt hqw_path (i := 0) (j := j)
      (by omega) hj_le
    rw [Walk.getVert_zero, hj_eq] at hnot; exact hnot hwz
  have hlen_lt :=
    hmax z b (Walk.cons hwz.symm qw) ((Walk.cons_isPath_iff _ _).mpr ⟨hqw_path, hz_not⟩)
  rw [Walk.length_cons, hqw_len] at hlen_lt; omega

private lemma isTree_induce_sdiff_leaves {T : SimpleGraph V} (hT : T.IsTree)
    {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) (L : Finset V) (hv₂L : v₂ ∉ L)
    (hL_nbr : ∀ w : V, T.Adj v₁ w → w ≠ v₂ → w ∈ L)
    (hL_uniq : ∀ l ∈ L, ∀ z : V, T.Adj l z → z = v₁) :
    (T.induce {x : V | x ≠ v₁ ∧ x ∉ L}).IsTree := by
  let S : Set V := {x : V | x ≠ v₁ ∧ x ∉ L}
  have hv₂S : v₂ ∈ S := ⟨hv₁₂.symm, hv₂L⟩
  refine ⟨(connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨v₂, hv₂S⟩⟩⟩, hT.isAcyclic.induce S⟩
  suffices hreach : ∀ z : S, (T.induce S).Reachable ⟨v₂, hv₂S⟩ z from
    (hreach x).symm.trans (hreach y)
  intro z
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath v₂ z.1
  have hqS : ∀ u ∈ q.support, u ∈ S := by
    have hnotL : ∀ u ∈ q.support, u ∉ L := fun u hu huL ↦ by
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu
      have hi0 : i ≠ 0 := by rintro rfl; exact hv₂L ((Walk.getVert_zero q ▸ hi_eq) ▸ huL)
      have hil : i ≠ q.length := by
        rintro rfl; exact z.2.2 ((Walk.getVert_length q ▸ hi_eq) ▸ huL)
      have h1 : T.Adj u (q.getVert (i - 1)) := by
        have := q.adj_getVert_succ (i := i - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega), hi_eq] at this; exact this.symm
      have h2 : T.Adj u (q.getVert (i + 1)) := by rw [← hi_eq]; exact q.adj_getVert_succ (by omega)
      have := hq.getVert_injOn (by omega : i - 1 ≤ q.length) (by omega : i + 1 ≤ q.length)
        ((hL_uniq u huL _ h1).trans (hL_uniq u huL _ h2).symm)
      omega
    intro u hu
    refine ⟨fun huv₁ ↦ ?_, hnotL u hu⟩
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    have hi_eq' : q.getVert i = v₁ := hi_eq.trans huv₁
    have hi0 : i ≠ 0 := by rintro rfl; exact hv₁₂ ((Walk.getVert_zero q ▸ hi_eq').symm)
    have hil : i ≠ q.length := by
      rintro rfl; exact z.2.1 ((Walk.getVert_length q).symm.trans hi_eq')
    have h1 : T.Adj v₁ (q.getVert (i - 1)) := by
      have := q.adj_getVert_succ (i := i - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), hi_eq'] at this; exact this.symm
    have h2 : T.Adj v₁ (q.getVert (i + 1)) := by rw [← hi_eq']; exact q.adj_getVert_succ (by omega)
    have hne12 : q.getVert (i - 1) ≠ q.getVert (i + 1) := fun heq ↦ by
      have := hq.getVert_injOn (by omega : i - 1 ≤ q.length) (by omega : i + 1 ≤ q.length) heq
      omega
    by_cases hprev : q.getVert (i - 1) = v₂
    · exact hnotL (q.getVert (i + 1)) (q.getVert_mem_support _)
        (hL_nbr _ h2 fun h ↦ hne12 (hprev.trans h.symm))
    · exact hnotL (q.getVert (i - 1)) (q.getVert_mem_support _) (hL_nbr _ h1 hprev)
  exact ⟨(q.induce S hqS).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩

private lemma exists_iso_coronaK1_inl_of_branch [Fintype V] {T : SimpleGraph V}
    {v₀ v₁ v₂ : V} (hv₀₁ : T.Adj v₀ v₁) (hv₁₂ : T.Adj v₁ v₂)
    {S : Set V} (hv₂S : v₂ ∈ S) (hS_compl : ∀ x : V, x ∉ S → x = v₁ ∨ x = v₀)
    {n : ℕ} (hn : 1 ≤ n) (hTdom : T.dominationNumber = n + 1)
    {H' : SimpleGraph (Fin n)} (hH' : H'.IsTree) (e' : T.induce S ≃g H'.coronaK1) :
    ∃ (e'' : T.induce S ≃g H'.coronaK1) (w : Fin n), e'' ⟨v₂, hv₂S⟩ = .inl w := by
  classical
  cases hy : e' ⟨v₂, hv₂S⟩ with
  | inl w => exact ⟨e', w, hy⟩
  | inr w =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · let sw : H'.coronaK1 ≃g H'.coronaK1 :=
        { toFun := Sum.swap, invFun := Sum.swap
          left_inv := Sum.swap_swap, right_inv := Sum.swap_swap
          map_rel_iff' := fun {x y} ↦ by
            cases x <;> cases y <;> (rename_i a b; obtain rfl := Subsingleton.elim a b; simp) }
      exact ⟨e'.trans sw, w, by simp [sw, hy]⟩
    · obtain ⟨w', hw'_ne⟩ := Fintype.exists_ne_of_one_lt_card (by simpa using hn2) w
      obtain ⟨q, _⟩ := hH'.connected.exists_isPath w w'
      have hww₁ : H'.Adj w q.snd := q.adj_snd (Walk.not_nil_of_ne hw'_ne.symm)
      let Dsmall : Finset V := insert v₁
        ((Finset.univ.erase w).image fun x : Fin n ↦ (e'.symm (.inl x)).1)
      have hDsmall_dom : T.IsDominatingSet (Dsmall : Set V) :=
        isDominatingSet_iff.mpr fun z ↦ or_iff_not_imp_left.mpr fun hz ↦ by
        simp only [Dsmall, Finset.coe_insert, Finset.coe_image, Finset.coe_erase,
          Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
          Set.mem_sdiff, Set.mem_singleton_iff, true_and, not_or, not_exists, not_and] at hz
        by_cases hzS : z ∈ S
        · cases hze : e' ⟨z, hzS⟩ with
          | inl x =>
            by_cases hxw : x = w
            · refine ⟨(e'.symm (.inl q.snd)).1, Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨q.snd, Finset.mem_erase.mpr ⟨hww₁.ne.symm, Finset.mem_univ _⟩, rfl⟩), ?_⟩
              change (T.induce S).Adj ⟨z, hzS⟩ (e'.symm (.inl q.snd))
              rw [← e'.map_rel_iff, e'.apply_symm_apply, hze, hxw]
              exact (coronaK1_adj_inl_inl H' w q.snd).mpr hww₁
            · exact (hz.2 x hxw (by rw [← hze, e'.symm_apply_apply])).elim
          | inr x =>
            by_cases hxw : x = w
            · have hzv : z = v₂ := congrArg Subtype.val
                (e'.injective ((hze.trans (congrArg Sum.inr hxw)).trans hy.symm))
              exact ⟨v₁, Finset.mem_insert_self _ _, hzv ▸ hv₁₂.symm⟩
            · refine ⟨(e'.symm (.inl x)).1, Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨x, Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ _⟩, rfl⟩), ?_⟩
              change (T.induce S).Adj ⟨z, hzS⟩ (e'.symm (.inl x))
              rw [← e'.map_rel_iff, e'.apply_symm_apply, hze]
              exact (coronaK1_adj_inr_inl H' x x).mpr rfl
        · rcases hS_compl z hzS with rfl | rfl
          · exact (hz.1 rfl).elim
          · exact ⟨v₁, Finset.mem_insert_self _ _, hv₀₁⟩
      have hDsmall_card : Dsmall.card ≤ n := (Finset.card_insert_le _ _).trans
        ((Nat.add_le_add_right Finset.card_image_le 1).trans_eq (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
          omega))
      have := T.dominationNumber_le_of_isDominatingSet hDsmall_dom; omega

private lemma exists_isTree_coronaK1_attach {T : SimpleGraph V} {v₀ v₁ v₂ : V} (hv₀₁ : T.Adj v₀ v₁)
    {S : Set V} (hv₀_notS : v₀ ∉ S) (hv₁_notS : v₁ ∉ S) (hv₂S : v₂ ∈ S)
    (hS_compl : ∀ x : V, x ∉ S → x = v₁ ∨ x = v₀)
    (hT_v1 : ∀ y : S, T.Adj v₁ y.1 ↔ y.1 = v₂) (hT_v0 : ∀ x : V, T.Adj v₀ x ↔ x = v₁)
    {n : ℕ} {H' : SimpleGraph (Fin n)} (hH' : H'.IsTree)
    (e'' : T.induce S ≃g H'.coronaK1) {w : Fin n} (he'' : e'' ⟨v₂, hv₂S⟩ = .inl w) :
    ∃ H : SimpleGraph (Fin (n + 1)), H.IsTree ∧ Nonempty (T ≃g H.coronaK1) := by
  classical
  let σ := optionEquivFinSucc n
  let H : SimpleGraph (Fin (n + 1)) := (H'.adjoinLeaf w).map σ
  let hH_iso : H'.adjoinLeaf w ≃g H :=
    { toEquiv := σ
      map_rel_iff' := fun {x y} ↦ by
        dsimp [H]; rw [map_adj']
        refine ⟨fun ⟨_, a, b, hab, ha, hb⟩ ↦ ?_,
          fun hab ↦ ⟨σ.injective.ne hab.ne, _, _, hab, rfl, rfl⟩⟩
        rw [σ.injective ha, σ.injective hb] at hab; exact hab }
  have hH_adj : ∀ x y : Fin (n + 1),
      H.Adj x y ↔ (H'.adjoinLeaf w).Adj (σ.symm x) (σ.symm y) := fun x y ↦ by
    have heq := hH_iso.map_rel_iff (a := σ.symm x) (b := σ.symm y)
    change H.Adj (σ (σ.symm x)) (σ (σ.symm y)) ↔ (H'.adjoinLeaf w).Adj (σ.symm x) (σ.symm y)
      at heq
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at heq; exact heq
  have hln : σ.symm (Fin.last n) = none := σ.symm_apply_eq.mpr rfl
  have hs_cast : ∀ j : Fin n, σ.symm j.castSucc = some j := fun j ↦ σ.symm_apply_eq.mpr rfl
  let invVert : Fin (n + 1) ⊕ Fin (n + 1) → V := fun
    | .inl i => match σ.symm i with | none => v₁ | some j => (e''.symm (.inl j)).1
    | .inr i => match σ.symm i with | none => v₀ | some j => (e''.symm (.inr j)).1
  let toVert : V → Fin (n + 1) ⊕ Fin (n + 1) := fun x ↦
    if hx : x ∈ S then Sum.map Fin.castSucc Fin.castSucc (e'' ⟨x, hx⟩)
    else if x = v₁ then .inl (Fin.last n) else .inr (Fin.last n)
  have hto_v1 : toVert v₁ = .inl (Fin.last n) := by simp [toVert, hv₁_notS]
  have hto_v0 : toVert v₀ = .inr (Fin.last n) := by simp [toVert, hv₀_notS, hv₀₁.ne]
  have hto_S : ∀ {x : V} (hx : x ∈ S),
      toVert x = Sum.map Fin.castSucc Fin.castSucc (e'' ⟨x, hx⟩) := fun hx ↦ by simp [toVert, hx]
  have hT_adj_v1_S : ∀ y : S, T.Adj v₁ y.1 ↔
      H.coronaK1.Adj (.inl (Fin.last n)) (Sum.map Fin.castSucc Fin.castSucc (e'' y)) := fun y ↦ by
    rw [hT_v1 y]
    cases hy_eq : e'' y with
    | inr j =>
      have hne1 : y.1 ≠ v₂ := fun h ↦ by
        have h1 : e'' y = e'' ⟨v₂, hv₂S⟩ := congrArg e'' (Subtype.ext h : y = ⟨v₂, hv₂S⟩)
        rw [hy_eq, he''] at h1; cases h1
      simp [hne1, (Fin.castSucc_lt_last j).ne.symm]
    | inl j =>
      rw [Sum.map_inl, coronaK1_adj_inl_inl, hH_adj, hln, hs_cast, attachLeaf_adj_none_some]
      exact ⟨fun h ↦ Sum.inl.inj ((hy_eq.symm.trans (congrArg e'' (Subtype.ext h))).trans he''),
        fun h ↦ congrArg Subtype.val
          (e''.injective ((hy_eq.trans (congrArg Sum.inl h)).trans he''.symm))⟩
  have hcross : ∀ (x : S) (y : V), y ∉ S →
      (H.coronaK1.Adj (toVert x.1) (toVert y) ↔ T.Adj x.1 y) := fun x y hy ↦ by
    rcases hS_compl y hy with hy1 | hy0
    · rw [hy1, hto_S x.2, hto_v1, T.adj_comm, H.coronaK1.adj_comm]; exact (hT_adj_v1_S x).symm
    · rw [hy0, hto_S x.2, hto_v0]
      have h1 : ¬ T.Adj x.1 v₀ := fun h ↦ hv₁_notS (((hT_v0 x.1).mp h.symm) ▸ x.2)
      have h2 : ¬ H.coronaK1.Adj (Sum.map Fin.castSucc Fin.castSucc (e'' ⟨x.1, x.2⟩))
          (.inr (Fin.last n)) := by
        cases e'' ⟨x.1, x.2⟩ with
        | inl j => simp [coronaK1_adj_inl_inr, (Fin.castSucc_lt_last j).ne]
        | inr j => simp [not_coronaK1_adj_inr_inr]
      simp [h1, h2]
  refine ⟨H, hH_iso.isTree_iff.mp (isTree_attachLeaf hH' w), ⟨{
    toFun := toVert, invFun := invVert
    left_inv := fun x ↦ by
      by_cases hx : x ∈ S
      · rw [hto_S hx]
        have hmemS : ∀ a : Fin n ⊕ Fin n,
            invVert (Sum.map Fin.castSucc Fin.castSucc a) = (e''.symm a).1 :=
          fun a ↦ by rcases a with j | j <;> simp [invVert, hs_cast]
        rw [hmemS, e''.symm_apply_apply]
      · rcases hS_compl x hx with hx1 | hx0
        · rw [hx1, hto_v1]; simp [invVert, hln]
        · rw [hx0, hto_v0]; simp [invVert, hln]
    right_inv := by
      rintro (i | i) <;> refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [invVert, hln, hto_v1]
      · have hj : invVert (.inl j.castSucc) = (e''.symm (.inl j)).1 := by simp [invVert, hs_cast]
        rw [hj, hto_S (e''.symm (.inl j)).2, e''.apply_symm_apply, Sum.map_inl]
      · simp [invVert, hln, hto_v0]
      · have hj : invVert (.inr j.castSucc) = (e''.symm (.inr j)).1 := by simp [invVert, hs_cast]
        rw [hj, hto_S (e''.symm (.inr j)).2, e''.apply_symm_apply, Sum.map_inr]
    map_rel_iff' := fun {x y} ↦ by
      change H.coronaK1.Adj (toVert x) (toVert y) ↔ T.Adj x y
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · rw [hto_S hx, hto_S hy]
        change H.coronaK1.Adj _ _ ↔ (T.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩
        rw [← e''.map_rel_iff]
        cases e'' ⟨x, hx⟩ <;> cases e'' ⟨y, hy⟩ <;>
          simp [hH_adj, hs_cast, Fin.castSucc_inj, not_coronaK1_adj_inr_inr]
      · exact hcross ⟨x, hx⟩ y hy
      · rw [T.adj_comm, H.coronaK1.adj_comm]; exact hcross ⟨y, hy⟩ x hx
      · rcases hS_compl x hx with hx1 | hx0 <;> rcases hS_compl y hy with hy1 | hy0
        · simp [hx1, hy1, hto_v1]
        · simp [hx1, hy0, hto_v1, hto_v0, hv₀₁.symm]
        · simp [hx0, hy1, hto_v0, hto_v1, hv₀₁]
        · simp [hx0, hy0, hto_v0] }⟩⟩

private lemma exists_isTree_coronaK1_iso_of_dominationNumber_eq :
    ∀ k : ℕ, ∀ {V : Type*} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = 2 * k → T.dominationNumber = k →
      ∃ H : SimpleGraph (Fin k), H.IsTree ∧ Nonempty (T ≃g H.coronaK1)
  | 0, _, _, _, hT, hcard, _ => by
    obtain ⟨x⟩ := hT.connected.nonempty; have := Fintype.card_pos_iff.mpr ⟨x⟩; omega
  | 1, _, _, _, hT, hcard, _ => exists_isTree_coronaK1_iso_two hT hcard
  | m + 2, V, _, T, hT, hcard, hdom => by
    classical
    have : Nonempty V := hT.connected.nonempty
    obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length T
    have hp3 : 3 ≤ p.length := three_le_length_of_max_isPath hT (by omega) (by omega) hp hmax
    have hinj : ∀ {i j : ℕ}, i ≤ 3 → j ≤ 3 → i ≠ j → p.getVert i ≠ p.getVert j :=
      fun hi hj hij h ↦ hij (hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) h)
    let v₀ := p.getVert 0; let v₁ := p.getVert 1; let v₂ := p.getVert 2; let v₃ := p.getVert 3
    have hv₀₁ : T.Adj v₀ v₁ := p.adj_getVert_succ (by omega)
    have hv₁₂ : T.Adj v₁ v₂ := p.adj_getVert_succ (by omega)
    have hv₂₃ : T.Adj v₂ v₃ := p.adj_getVert_succ (by omega)
    let L : Finset V := (T.neighborFinset v₁).erase v₂
    have hv₀L : v₀ ∈ L := Finset.mem_erase.mpr
      ⟨hinj (by omega) (by omega) (by omega), (T.mem_neighborFinset v₁ v₀).mpr hv₀₁.symm⟩
    have hv₁L : v₁ ∉ L := fun h ↦ T.notMem_neighborFinset_self v₁ (Finset.mem_of_mem_erase h)
    have hv₂L : v₂ ∉ L := Finset.notMem_erase v₂ _
    have hL_nbr : ∀ w : V, T.Adj v₁ w → w ≠ v₂ → w ∈ L := fun w hw hw2 ↦
      Finset.mem_erase.mpr ⟨hw2, (T.mem_neighborFinset v₁ w).mpr hw⟩
    have hL_uniq : ∀ l ∈ L, ∀ z : V, T.Adj l z → z = v₁ := fun l hl z hlz ↦ by
      rw [Finset.mem_erase, T.mem_neighborFinset] at hl
      exact forall_adj_eq_of_adj_second_ne hT hp hp3 hmax hl.2 hl.1 z hlz
    let S : Set V := {x : V | x ≠ v₁ ∧ x ∉ L}
    let T' : SimpleGraph S := T.induce S
    have hv₂S : v₂ ∈ S := ⟨(hinj (by omega) (by omega) (by omega)).symm, hv₂L⟩
    have hv₃S : v₃ ∈ S := ⟨(hinj (by omega) (by omega) (by omega)).symm, fun h ↦
      hinj (by omega) (by omega) (by omega) (hL_uniq v₃ h v₂ hv₂₃.symm).symm⟩
    have hT'_tree : T'.IsTree :=
      isTree_induce_sdiff_leaves hT (hinj (by omega) (by omega) (by omega)) L hv₂L hL_nbr hL_uniq
    have hS_card : Fintype.card S + L.card + 1 = Fintype.card V := by
      have hsub : (insert v₁ L : Finset V).card = L.card + 1 := Finset.card_insert_of_notMem hv₁L
      have hcompl : Fintype.card S = (Finset.univ \ insert v₁ L).card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by
          simp [S, Finset.mem_sdiff, Finset.mem_insert, not_or])
      have htot := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert v₁ L))
      rw [Finset.card_univ] at htot; omega
    have hore := hT'_tree.connected.two_mul_dominationNumber_le_card
      (Fintype.one_lt_card_iff.mpr ⟨⟨v₂, hv₂S⟩, ⟨v₃, hv₃S⟩,
        Subtype.coe_ne_coe.mp (hinj (by omega) (by omega) (by omega))⟩)
    have hdom_le : T.dominationNumber ≤ T'.dominationNumber + 1 := by
      obtain ⟨D', hD', hD'c⟩ := T'.exists_isDominatingSet_card_eq_dominationNumber
      let D : Finset V := insert v₁ (D'.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hD_dom : T.IsDominatingSet (D : Set V) :=
        isDominatingSet_iff.mpr fun w ↦ or_iff_not_imp_left.mpr fun hw ↦ by
        simp only [D, Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff,
          Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk, not_or, not_exists,
          not_and] at hw
        by_cases hwL : w ∈ L
        · exact ⟨v₁, Finset.mem_insert_self _ _,
            (T.mem_neighborFinset v₁ w).mp (Finset.mem_of_mem_erase hwL) |>.symm⟩
        · obtain ⟨y, hyD', hwy⟩ :=
            (isDominatingSet_iff.mp hD' ⟨w, hw.1, hwL⟩).resolve_left fun h ↦
              hw.2 ⟨w, hw.1, hwL⟩ h rfl
          exact ⟨y.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨y, Finset.mem_coe.mp hyD', rfl⟩), hwy⟩
      exact (T.dominationNumber_le_of_isDominatingSet hD_dom).trans
        ((Finset.card_insert_le _ _).trans_eq (by rw [Finset.card_map, hD'c]))
    have hL_pos : 1 ≤ L.card := Finset.card_pos.mpr ⟨v₀, hv₀L⟩
    have hL_eq1 : L.card = 1 := by omega
    have hL_eq_sing : L = {v₀} := Finset.card_eq_one.mp hL_eq1 |>.elim fun x hx ↦
      (Finset.mem_singleton.mp (hx ▸ hv₀L) ▸ hx)
    obtain ⟨H', hH'_tree, ⟨e'⟩⟩ :=
      exists_isTree_coronaK1_iso_of_dominationNumber_eq (m + 1) hT'_tree (by omega) (by omega)
    have hS_compl : ∀ x : V, x ∉ S → x = v₁ ∨ x = v₀ := fun x hx ↦ by
      by_cases hx1 : x = v₁; · exact Or.inl hx1
      · exact Or.inr (Finset.mem_singleton.mp
          (hL_eq_sing ▸ by by_contra hnot; exact hx ⟨hx1, hnot⟩))
    obtain ⟨e'', w, he''⟩ := exists_iso_coronaK1_inl_of_branch hv₀₁ hv₁₂ hv₂S hS_compl
      (by omega) hdom hH'_tree e'
    exact exists_isTree_coronaK1_attach hv₀₁ (show v₀ ∉ S from fun h ↦ h.2 hv₀L)
      (show v₁ ∉ S from fun h ↦ h.1 rfl) hv₂S hS_compl
      (fun y ↦ ⟨fun h ↦ by_contra fun hy2 ↦ y.2.2 (hL_nbr y.1 h hy2), fun h ↦ h ▸ hv₁₂⟩)
      (fun x ↦ ⟨fun h ↦ hL_uniq v₀ hv₀L x h, fun h ↦ h ▸ hv₀₁⟩) hH'_tree e'' he''

/-- Payan–Xuong / Fink–Jacobson–Kinch–Roberts characterization of half-order domination in trees:
a finite tree `T` on an even number of vertices satisfies `T.dominationNumber = Fintype.card V / 2`
iff it is isomorphic to `H.coronaK1` for some tree `H` on `Fintype.card V / 2` vertices. -/
theorem IsTree.dominationNumber_eq_half_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (heven : Even (Fintype.card V)) :
    T.dominationNumber = Fintype.card V / 2 ↔
      ∃ H : SimpleGraph (Fin (Fintype.card V / 2)), H.IsTree ∧ Nonempty (T ≃g H.coronaK1) := by
  constructor
  · intro hdom
    obtain ⟨k, hk⟩ := heven
    have hk_eq : Fintype.card V / 2 = k := by omega
    rw [hk_eq] at hdom ⊢
    exact exists_isTree_coronaK1_iso_of_dominationNumber_eq k hT (by omega) hdom
  · rintro ⟨H, _, ⟨e⟩⟩
    rw [e.dominationNumber_eq, dominationNumber_coronaK1, Fintype.card_fin]

end CoronaAndHalfOrder

/-! ### 5. Edge Subdivision and Disjoint Neighborhoods -/

section SubdivisionAndDisjoint

variable {V : Type*}

/-- Subdividing an edge `e ∈ G.edgeSet` cannot decrease the domination number:
`G.dominationNumber ≤ (G.subdivideEdge e).dominationNumber`. -/
theorem dominationNumber_le_dominationNumber_subdivideEdge [Fintype V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.dominationNumber ≤ (G.subdivideEdge e).dominationNumber := by
  classical
  induction e with | h u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp he
  obtain ⟨S, hS, hcard⟩ := (G.subdivideEdge s(u, v)).exists_isDominatingSet_card_eq_dominationNumber
  let S₀ : Finset V := S.preimage Sum.inl Sum.inl_injective.injOn
  by_cases hr : Sum.inr () ∈ S
  · let D : Finset V := insert u S₀
    have hD_dom : G.IsDominatingSet (D : Set V) :=
      isDominatingSet_iff.mpr fun w ↦ or_iff_not_imp_left.mpr fun hw ↦ by
      simp only [D, S₀, Finset.coe_insert, Finset.coe_preimage, Set.mem_insert_iff,
        Set.mem_preimage, Finset.mem_coe, not_or] at hw
      obtain ⟨z, hzS, hadj⟩ := (isDominatingSet_iff.mp hS (Sum.inl w)).resolve_left hw.2
      rcases z with x | ⟨⟩
      · rw [subdivideEdge_adj_inl_inl] at hadj
        exact ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_preimage.mpr (Finset.mem_coe.mp hzS))), hadj.1⟩
      · rw [subdivideEdge_adj_inl_inr, Sym2.mem_iff] at hadj
        exact ⟨u, by simp [D], (hadj.resolve_left hw.1) ▸ huv.symm⟩
    have hS₀_card : S₀.card + 1 ≤ S.card := by
      let img : Finset (V ⊕ Unit) := S₀.image (Sum.inl : V → V ⊕ Unit)
      have himg : insert (Sum.inr ()) img ⊆ S := by
        rintro (x | ⟨⟩) hx
        · simp only [img, S₀, Finset.mem_insert, Finset.mem_image, Finset.mem_preimage,
            reduceCtorEq, Sum.inl.injEq, exists_eq_right, false_or] at hx
          exact hx
        · exact hr
      calc S₀.card + 1 = (insert (Sum.inr ()) img).card := by
            rw [Finset.card_insert_of_notMem (by simp [img]),
              Finset.card_image_of_injective _ Sum.inl_injective]
        _ ≤ S.card := Finset.card_le_card himg
    exact (G.dominationNumber_le_of_isDominatingSet hD_dom).trans
      ((Finset.card_insert_le _ _).trans (hS₀_card.trans_eq hcard))
  · have hD_dom : G.IsDominatingSet (S₀ : Set V) :=
      isDominatingSet_iff.mpr fun w ↦ or_iff_not_imp_left.mpr fun hw ↦ by
      obtain ⟨z, hzS, hadj⟩ :=
        (isDominatingSet_iff.mp hS (Sum.inl w)).resolve_left fun h ↦ hw (by simpa [S₀] using h)
      rcases z with x | ⟨⟩
      · rw [subdivideEdge_adj_inl_inl] at hadj; exact ⟨x, by simpa [S₀] using hzS, hadj.1⟩
      · exact (hr (Finset.mem_coe.mp hzS)).elim
    have hS₀_card : S₀.card ≤ S.card := by
      rw [← Finset.card_image_of_injective S₀ (Sum.inl_injective : Function.Injective
        (Sum.inl : V → V ⊕ Unit))]
      exact Finset.card_le_card fun z hz ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; simpa [S₀] using hx
    exact (G.dominationNumber_le_of_isDominatingSet hD_dom).trans (hS₀_card.trans_eq hcard)

/-- Subdividing an edge increases the domination number by at most `1`:
`(G.subdivideEdge e).dominationNumber ≤ G.dominationNumber + 1`. -/
theorem dominationNumber_subdivideEdge_le_add_one [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    (G.subdivideEdge e).dominationNumber ≤ G.dominationNumber + 1 := by
  classical
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  let D' : Finset (V ⊕ Unit) := insert (Sum.inr ()) (D.image Sum.inl)
  have hD'_dom : (G.subdivideEdge e).IsDominatingSet (D' : Set (V ⊕ Unit)) := by
    rw [isDominatingSet_iff]
    rintro (w | ⟨⟩)
    · refine or_iff_not_imp_left.mpr fun hw ↦ ?_
      have hwD : w ∉ D := fun h ↦ hw (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)))
      obtain ⟨x, hxD, hwx⟩ := (isDominatingSet_iff.mp hD w).resolve_left hwD
      by_cases hwe : s(w, x) = e
      · exact ⟨.inr (), by simp [D'], (subdivideEdge_adj_inl_inr G e w ()).mpr
          (hwe ▸ Sym2.mem_mk_left w x)⟩
      · exact ⟨.inl x, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hxD))),
          (subdivideEdge_adj_inl_inl G e w x).mpr ⟨hwx, hwe⟩⟩
    · exact Or.inl (by simp [D'])
  exact ((G.subdivideEdge e).dominationNumber_le_of_isDominatingSet hD'_dom).trans
    ((Finset.card_insert_le _ _).trans_eq (by
      rw [Finset.card_image_of_injective _ (Sum.inl_injective : Function.Injective
        (Sum.inl : V → V ⊕ Unit)), hcard]))

private lemma dominationNumber_subdivideEdge_eq_aux [Fintype V] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) {D : Finset V} (hD : G.IsDominatingSet (D : Set V))
    (hcard : D.card = G.dominationNumber) (hu : u ∈ D)
    (hv : v ∈ D ∨ ∃ w ∈ D, w ≠ u ∧ G.Adj v w) :
    (G.subdivideEdge s(u, v)).dominationNumber = G.dominationNumber := by
  classical
  refine le_antisymm ?_ (dominationNumber_le_dominationNumber_subdivideEdge hadj)
  let D' : Finset (V ⊕ Unit) := D.image Sum.inl
  have hD'_dom : (G.subdivideEdge s(u, v)).IsDominatingSet (D' : Set (V ⊕ Unit)) := by
    rw [isDominatingSet_iff]
    rintro (x | ⟨⟩)
    · refine or_iff_not_imp_left.mpr fun hx ↦ ?_
      have hxD : x ∉ D := fun h ↦ hx (by simpa [D'] using h)
      by_cases hxv : x = v
      · rcases hv with hvD | ⟨w, hwD, hwu, hvw⟩
        · exact (hxD (hxv ▸ hvD)).elim
        · have hne_e : s(x, w) ≠ s(u, v) := fun heq ↦ by
            rw [hxv, Sym2.eq_iff] at heq
            exact heq.elim (fun ⟨h, _⟩ ↦ hadj.ne h.symm) (fun ⟨_, h⟩ ↦ hwu h)
          exact ⟨.inl w, by simp [D', hwD],
            (subdivideEdge_adj_inl_inl G s(u, v) x w).mpr ⟨hxv ▸ hvw, hne_e⟩⟩
      · obtain ⟨y, hyD, hxy⟩ := (isDominatingSet_iff.mp hD x).resolve_left hxD
        have hne_e : s(x, y) ≠ s(u, v) := fun heq ↦ by
          rw [Sym2.eq_iff] at heq; exact heq.elim (fun ⟨h, _⟩ ↦ hxD (h ▸ hu)) (fun ⟨h, _⟩ ↦ hxv h)
        exact ⟨.inl y, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hyD)),
          (subdivideEdge_adj_inl_inl G s(u, v) x y).mpr ⟨hxy, hne_e⟩⟩
    · exact Or.inr ⟨.inl u, by simp [D', hu],
        (subdivideEdge_adj_inr_inl G s(u, v) () u).mpr (Sym2.mem_mk_left u v)⟩
  exact ((G.subdivideEdge s(u, v)).dominationNumber_le_of_isDominatingSet hD'_dom).trans_eq
    (by rw [Finset.card_image_of_injective _ Sum.inl_injective, hcard])

/-- Subdividing an edge `s(u, v)` whose endpoints both belong to a minimum dominating finset `D`
preserves the domination number. -/
theorem dominationNumber_subdivideEdge_eq_of_mem [Fintype V] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) {D : Finset V} (hD : G.IsDominatingSet (D : Set V))
    (hcard : D.card = G.dominationNumber) (hu : u ∈ D) (hv : v ∈ D) :
    (G.subdivideEdge s(u, v)).dominationNumber = G.dominationNumber :=
  dominationNumber_subdivideEdge_eq_aux hadj hD hcard hu (Or.inl hv)

/-- Subdividing an edge `s(u, v)` where `u ∈ D` and `v` has another neighbor `w ∈ D` (`w ≠ u`)
for a minimum dominating finset `D` preserves the domination number. -/
theorem dominationNumber_subdivideEdge_eq_of_mem_of_adj_mem [Fintype V] {G : SimpleGraph V}
    {u v w : V} (hadj : G.Adj u v) {D : Finset V} (hD : G.IsDominatingSet (D : Set V))
    (hcard : D.card = G.dominationNumber) (hu : u ∈ D) (hw : w ∈ D)
    (hvw : G.Adj v w) (hwu : w ≠ u) :
    (G.subdivideEdge s(u, v)).dominationNumber = G.dominationNumber :=
  dominationNumber_subdivideEdge_eq_aux hadj hD hcard hu (Or.inr ⟨w, hw, hwu, hvw⟩)

/-- Sharpness witness for `dominationNumber_subdivideEdge_eq_of_mem`: on `pathGraph 3` with
minimum dominating set `{1}`, subdividing `s(1, 0)` yields a graph isomorphic to `pathGraph 4`
whose domination number increases from `1` to `2`. -/
theorem not_dominationNumber_subdivideEdge_eq_pathGraph_three :
    ∃ (D : Finset (Fin 3)) (u v : Fin 3),
      (pathGraph 3).IsDominatingSet (D : Set (Fin 3)) ∧
      D.card = (pathGraph 3).dominationNumber ∧
      (pathGraph 3).Adj u v ∧ u ∈ D ∧
      ((pathGraph 3).subdivideEdge s(u, v)).dominationNumber ≠ (pathGraph 3).dominationNumber := by
  refine ⟨{1}, 1, 0, ?_, ?_, by decide, Finset.mem_singleton_self 1, ?_⟩
  · rw [isDominatingSet_iff]
    intro x
    refine or_iff_not_imp_left.mpr fun hx ↦ ⟨1, Finset.mem_singleton_self 1, ?_⟩
    have hx' : x ≠ 1 := by simpa using hx
    fin_cases x <;> simp_all [pathGraph_adj]
  · rw [dominationNumber_pathGraph]; decide
  · let f : Fin 3 ⊕ Unit ≃ Fin 4 :=
      { toFun := fun | .inl 0 => 0 | .inl 1 => 2 | .inl 2 => 3 | .inr () => 1
        invFun := fun | 0 => .inl 0 | 1 => .inr () | 2 => .inl 1 | 3 => .inl 2
        left_inv := by
          rintro (i | ⟨⟩)
          · fin_cases i <;> rfl
          · rfl
        right_inv := by intro j; fin_cases j <;> rfl }
    have hiso : (pathGraph 3).subdivideEdge s(1, 0) ≃g pathGraph 4 :=
      { toEquiv := f
        map_rel_iff' := by
          rintro (a | ⟨⟩) (b | ⟨⟩)
          · simp only [f, pathGraph_adj, subdivideEdge_adj_inl_inl, ne_eq, Sym2.eq, Sym2.rel_iff',
              Prod.mk.injEq, Prod.swap_prod_mk, not_or, not_and]
            fin_cases a <;> fin_cases b <;> decide
          · fin_cases a <;> simp [f, pathGraph_adj]
          · fin_cases b <;> simp [f, pathGraph_adj]
          · simp [f] }
    rw [hiso.dominationNumber_eq, dominationNumber_pathGraph, dominationNumber_pathGraph]; decide

/-- In a tree `T`, closed neighborhoods `{T.closedNeighborSet u | u ∈ D}` of vertices pairwise at
distance at least `3` are pairwise disjoint. -/
theorem IsTree.pairwise_disjoint_closedNeighborSet_of_three_le_dist {T : SimpleGraph V}
    (hT : T.IsTree) {D : Set V} (hdist : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → 3 ≤ T.dist u v) :
    D.PairwiseDisjoint T.closedNeighborSet := by
  intro u hu v hv huv
  change Disjoint (T.closedNeighborSet u) (T.closedNeighborSet v)
  rw [Set.disjoint_left]
  intro w hwu hwv
  rw [mem_closedNeighborSet] at hwu hwv
  have h1 : T.dist u w ≤ 1 :=
    hwu.elim (fun h ↦ by simp [h]) (fun h ↦ (dist_eq_one_iff_adj.mpr h).le)
  have h2 : T.dist w v ≤ 1 :=
    hwv.elim (fun h ↦ by simp [h]) (fun h ↦ (dist_eq_one_iff_adj.mpr h.symm).le)
  have htri := hT.connected.dist_triangle (u := u) (v := w) (w := v)
  have h3 := hdist u hu v hv huv
  omega

/-- Finset-valued form of `IsTree.pairwise_disjoint_closedNeighborSet_of_three_le_dist`. -/
theorem IsTree.pairwise_disjoint_closedNeighborFinset_of_three_le_dist [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hdist : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → 3 ≤ T.dist u v) :
    D.PairwiseDisjoint T.closedNeighborFinset := by
  intro u hu v hv huv
  change Disjoint (T.closedNeighborFinset u) (T.closedNeighborFinset v)
  rw [← Finset.disjoint_coe, coe_closedNeighborFinset, coe_closedNeighborFinset]
  exact hT.pairwise_disjoint_closedNeighborSet_of_three_le_dist hdist hu hv huv

end SubdivisionAndDisjoint

end SimpleGraph
