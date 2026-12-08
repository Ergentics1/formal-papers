module

public import PaperLib.Combinatorics.TotalDomination.Basic
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.Domination.MultiDomination
public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Total Distance $k$-Domination, $k$-Degree Sequences, and Tree Metric Bounds

Reusable Layer-3 foundations for total distance $k$-domination
(`SimpleGraph.IsTotalDistDominatingSet`) and the total distance $k$-domination number
$\gamma_k^t(G)$ (`SimpleGraph.totalDistDomNum`), descending $k$-degree sequences
(`SimpleGraph.sortedDistDegreeSeqDesc`) and prefix-sum bounds, supergraph antitonicity of
eccentricity and radius, tree radius--diameter and path-$k$-neighborhood bounds, and concrete
finite witnesses on canonical `Mathlib` `SimpleGraph` carriers.

## Main declarations

- **Total distance $k$-domination**: `SimpleGraph.IsTotalDistDominatingSet`,
  `SimpleGraph.isTotalDistDominatingSet_def`, `SimpleGraph.isTotalDistDominatingSet_iff`,
  `SimpleGraph.isTotalDistDominatingSet_iff_one_le_edist`,
  `SimpleGraph.isTotalDistDominatingSet_one_iff`,
  `SimpleGraph.isTotalDistDominatingSet_zero_iff`,
  `SimpleGraph.isTotalDistDominatingSet_empty_iff`,
  `SimpleGraph.isTotalDistDominatingSet_univ_iff`,
  `SimpleGraph.HasNoIsolatedVertices.graphPower_of_one_le`,
  `SimpleGraph.IsTotalDistDominatingSet.hasNoIsolatedVertices_graphPower`,
  `SimpleGraph.IsTotalDistDominatingSet.mono`,
  `SimpleGraph.IsTotalDistDominatingSet.mono_k`,
  `SimpleGraph.IsTotalDistDominatingSet.of_le`,
  `SimpleGraph.Iso.isTotalDistDominatingSet_image_iff`,
  `SimpleGraph.totalDistDomNum`, `SimpleGraph.totalDistDomNum_def`,
  `SimpleGraph.totalDistDomNum_one`, `SimpleGraph.totalDistDomNum_zero`,
  `SimpleGraph.totalDistDomNum_of_isEmpty`,
  `SimpleGraph.exists_isTotalDistDominatingSet_card_eq_totalDistDomNum`,
  `SimpleGraph.totalDistDomNum_le_of_isTotalDistDominatingSet`,
  `SimpleGraph.totalDistDomNum_le_card`,
  `SimpleGraph.two_le_totalDistDomNum_of_nonempty`,
  `SimpleGraph.totalDistDomNum_anti_k`, `SimpleGraph.totalDistDomNum_le_of_le`,
  `SimpleGraph.Iso.totalDistDomNum_eq`, `SimpleGraph.totalDistDomNum_top`,
  `SimpleGraph.totalDistDomNum_starGraph`.
- **Descending $k$-degree sequence**: `SimpleGraph.sortedDistDegreeSeqDesc`,
  `SimpleGraph.sortedDistDegreeSeqDesc_def`,
  `SimpleGraph.sortedDistDegreeSeqDesc_eq_comp_sortDesc`,
  `SimpleGraph.antitone_sortedDistDegreeSeqDesc`,
  `SimpleGraph.sortedDistDegreeSeqDesc_zero_eq_maxDegree`,
  `SimpleGraph.sum_relDegree_le_sum_sortedDistDegreeSeqDesc`,
  `SimpleGraph.sum_relDegree_le_sum_filter_sortedDistDegreeSeqDesc`,
  `SimpleGraph.sum_relDegree_le_sum_fin_sortedDistDegreeSeqDesc`.
- **Metric antitonicity & tree bounds**: `SimpleGraph.eccent_anti`,
  `SimpleGraph.radius_anti`, `SimpleGraph.Connected.radius_toNat_anti`,
  `SimpleGraph.IsTree.two_mul_radius_toNat_le_diam_add_one`,
  `SimpleGraph.IsTree.card_distDom_support_le_two_mul`.
- **Concrete witnesses**: `SimpleGraph.isTotalDistDominatingSet_two_pathGraph_four`,
  `SimpleGraph.not_isTotalDistDominatingSet_two_pathGraph_four_empty`,
  `SimpleGraph.totalDistDomNum_pathGraph_four_two`,
  `SimpleGraph.sortedDistDegreeSeqDesc_pathGraph_four_two_zero`,
  `SimpleGraph.totalDistDomNum_starGraph_fin_four_two`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Total Distance $k$-Dominating Sets and $\gamma_k^t(G)$ -/

section TotalDistDomination

variable {V W : Type*}

/-- A vertex set `S` is a **total distance `k`-dominating set** (or **total `k`-dominating
set**) of `G` if `S` is a total dominating set of the `k`-th distance power `G.graphPower k`. -/
def IsTotalDistDominatingSet (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  IsTotalDominatingSet (G.graphPower k) S

/-- Definitional unfolding of `SimpleGraph.IsTotalDistDominatingSet`. -/
lemma isTotalDistDominatingSet_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsTotalDistDominatingSet k S = IsTotalDominatingSet (G.graphPower k) S := rfl

/-- Extended-distance characterization of total distance `k`-dominating sets: every vertex `v`
lies at distance at most `k` from some distinct vertex `u ∈ S`. -/
@[grind =]
lemma isTotalDistDominatingSet_iff {G : SimpleGraph V} {k : ℕ} {S : Set V} :
    G.IsTotalDistDominatingSet k S ↔ ∀ v : V, ∃ u ∈ S, u ≠ v ∧ G.edist v u ≤ k := by
  rw [isTotalDistDominatingSet_def, isTotalDominatingSet_iff]
  refine forall_congr' fun v ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [graphPower_adj, ne_comm]

/-- Punctured-ball characterization of total distance `k`-dominating sets: every vertex `v` has
some `u ∈ S` with `1 ≤ G.edist v u ∧ G.edist v u ≤ k`. -/
theorem isTotalDistDominatingSet_iff_one_le_edist {G : SimpleGraph V} {k : ℕ} {S : Set V} :
    G.IsTotalDistDominatingSet k S ↔ ∀ v : V, ∃ u ∈ S, 1 ≤ G.edist v u ∧ G.edist v u ≤ k := by
  rw [isTotalDistDominatingSet_iff]
  refine forall_congr' fun v ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  refine and_congr_left fun _ ↦ ?_
  rw [Order.one_le_iff_pos, pos_iff_ne_zero]
  exact not_congr (eq_comm.trans edist_eq_zero_iff.symm)

/-- Total distance `1`-domination coincides with ordinary total domination. -/
@[simp]
lemma isTotalDistDominatingSet_one_iff {G : SimpleGraph V} {S : Set V} :
    G.IsTotalDistDominatingSet 1 S ↔ IsTotalDominatingSet G S := by
  rw [isTotalDistDominatingSet_def, graphPower_one]

/-- A set is total distance `0`-dominating iff the vertex type is empty. -/
@[simp]
lemma isTotalDistDominatingSet_zero_iff {G : SimpleGraph V} {S : Set V} :
    G.IsTotalDistDominatingSet 0 S ↔ IsEmpty V := by
  rw [isTotalDistDominatingSet_def, graphPower_zero]
  refine ⟨fun h ↦ ⟨fun v ↦ ?_⟩,
    fun _ ↦ (isTotalDominatingSet_iff (⊥ : SimpleGraph V) S).mpr fun v ↦ isEmptyElim v⟩
  obtain ⟨_, _, hadj⟩ := (isTotalDominatingSet_iff (⊥ : SimpleGraph V) S).mp h v
  exact hadj

/-- The empty set is total distance `k`-dominating iff the vertex type is empty. -/
@[simp]
lemma isTotalDistDominatingSet_empty_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsTotalDistDominatingSet k ∅ ↔ IsEmpty V := by
  rw [isTotalDistDominatingSet_def, isTotalDominatingSet_empty_iff]

/-- The full vertex set `Set.univ` is total distance `k`-dominating iff `G.graphPower k` has no
isolated vertices. -/
@[simp]
lemma isTotalDistDominatingSet_univ_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsTotalDistDominatingSet k Set.univ ↔ (G.graphPower k).HasNoIsolatedVertices := by
  rw [isTotalDistDominatingSet_def, isTotalDominatingSet_univ_iff]

/-- For `1 ≤ k`, if `G` has no isolated vertices then `G.graphPower k` has no isolated
vertices. -/
lemma HasNoIsolatedVertices.graphPower_of_one_le {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) {k : ℕ} (hk : 1 ≤ k) :
    (G.graphPower k).HasNoIsolatedVertices :=
  PaperLib.SimpleGraph.HasNoIsolatedVertices.of_le
    (by simpa [graphPower_one] using graphPower_mono (le_refl G) hk) hG

/-- Existence of a total distance `k`-dominating set forces `G.graphPower k` to have no isolated
vertices. -/
lemma IsTotalDistDominatingSet.hasNoIsolatedVertices_graphPower {G : SimpleGraph V} {k : ℕ}
    {S : Set V} (hS : G.IsTotalDistDominatingSet k S) :
    (G.graphPower k).HasNoIsolatedVertices :=
  IsTotalDominatingSet.hasNoIsolatedVertices hS

/-- Total distance `k`-dominating sets are upward closed under subset inclusion. -/
lemma IsTotalDistDominatingSet.mono {G : SimpleGraph V} {k : ℕ} {S T : Set V}
    (hS : G.IsTotalDistDominatingSet k S) (hST : S ⊆ T) :
    G.IsTotalDistDominatingSet k T :=
  IsTotalDominatingSet.mono hS hST

/-- Total distance `k`-domination is preserved under increasing the distance threshold `k`. -/
lemma IsTotalDistDominatingSet.mono_k {G : SimpleGraph V} {k₁ k₂ : ℕ} {S : Set V}
    (hS : G.IsTotalDistDominatingSet k₁ S) (hk : k₁ ≤ k₂) :
    G.IsTotalDistDominatingSet k₂ S :=
  IsTotalDominatingSet.of_le hS (graphPower_mono le_rfl hk)

/-- Total distance `k`-domination is preserved under passing to a spanning supergraph `G ≤ H`. -/
lemma IsTotalDistDominatingSet.of_le {G H : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : G.IsTotalDistDominatingSet k S) (hGH : G ≤ H) :
    H.IsTotalDistDominatingSet k S :=
  IsTotalDominatingSet.of_le hS (graphPower_mono hGH le_rfl)

/-- Graph isomorphisms preserve and reflect total distance `k`-dominating sets. -/
lemma Iso.isTotalDistDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (S : Set V) :
    H.IsTotalDistDominatingSet k (e '' S) ↔ G.IsTotalDistDominatingSet k S :=
  PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff (e.graphPower k) S

/-- The **total distance `k`-domination number** $\gamma_k^t(G)$ of a finite graph `G`, defined
as `totalDominationNumber (G.graphPower k)` (note: defaults to `0` on `Nat` `sInf` when
`G.graphPower k` has an isolated vertex). -/
noncomputable def totalDistDomNum [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  totalDominationNumber (G.graphPower k)

/-- Definitional unfolding of `SimpleGraph.totalDistDomNum`. -/
lemma totalDistDomNum_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.totalDistDomNum k = totalDominationNumber (G.graphPower k) := rfl

/-- The total distance `1`-domination number equals the ordinary total domination number. -/
@[simp]
lemma totalDistDomNum_one [Fintype V] (G : SimpleGraph V) :
    G.totalDistDomNum 1 = totalDominationNumber G := by
  rw [totalDistDomNum_def, graphPower_one]

/-- The total distance `0`-domination number is `0` (achieved by `∅` when `V` is empty, and by
the `Nat` infimum of the empty set when `V` is nonempty). -/
@[simp]
lemma totalDistDomNum_zero [Fintype V] (G : SimpleGraph V) : G.totalDistDomNum 0 = 0 := by
  cases isEmpty_or_nonempty V with
  | inl _ => rw [totalDistDomNum_def, totalDominationNumber_of_isEmpty]
  | inr _ =>
    rw [totalDistDomNum_def, totalDominationNumber_def]
    have hempty :
        {m | ∃ S : Finset V, IsTotalDominatingSet (G.graphPower 0) (S : Set V) ∧ S.card = m} =
          ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨S, hS, _⟩
      have hE : IsEmpty V :=
        (isTotalDistDominatingSet_zero_iff (G := G) (S := (S : Set V))).mp hS
      exact hE.false (Classical.arbitrary V)
    rw [hempty, Nat.sInf_empty]

/-- On an empty finite vertex type, every total distance `k`-domination number is `0`. -/
@[simp]
lemma totalDistDomNum_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.totalDistDomNum k = 0 := by
  rw [totalDistDomNum_def, totalDominationNumber_of_isEmpty]

/-- Every finite graph whose `k`-th distance power has no isolated vertices admits a total
distance `k`-dominating finset achieving `G.totalDistDomNum k`. -/
theorem exists_isTotalDistDominatingSet_card_eq_totalDistDomNum [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hG : (G.graphPower k).HasNoIsolatedVertices) :
    ∃ S : Finset V, G.IsTotalDistDominatingSet k (S : Set V) ∧ S.card = G.totalDistDomNum k :=
  exists_isTotalDominatingSet_card_eq_totalDominationNumber hG

/-- Any total distance `k`-dominating finset has cardinality at least `G.totalDistDomNum k`. -/
lemma totalDistDomNum_le_of_isTotalDistDominatingSet [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset V} (hS : G.IsTotalDistDominatingSet k (S : Set V)) :
    G.totalDistDomNum k ≤ S.card :=
  totalDominationNumber_le_of_isTotalDominatingSet hS

/-- When `G.graphPower k` has no isolated vertices, `G.totalDistDomNum k ≤ Fintype.card V`. -/
lemma totalDistDomNum_le_card [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : (G.graphPower k).HasNoIsolatedVertices) : G.totalDistDomNum k ≤ Fintype.card V :=
  totalDominationNumber_le_card hG

/-- Every nonempty finite graph whose `k`-th distance power has no isolated vertices satisfies
$2 \le \gamma_k^t(G)$. -/
theorem two_le_totalDistDomNum_of_nonempty [Fintype V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (hG : (G.graphPower k).HasNoIsolatedVertices) : 2 ≤ G.totalDistDomNum k :=
  two_le_totalDominationNumber_of_nonempty hG

/-- Whenever `G.graphPower k₁` has no isolated vertices and `k₁ ≤ k₂`,
$\gamma_{k_2}^t(G) \le \gamma_{k_1}^t(G)$. -/
theorem totalDistDomNum_anti_k [Fintype V] {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hG : (G.graphPower k₁).HasNoIsolatedVertices) (hk : k₁ ≤ k₂) :
    G.totalDistDomNum k₂ ≤ G.totalDistDomNum k₁ :=
  totalDominationNumber_le_of_le (graphPower_mono le_rfl hk) hG

/-- Whenever `G ≤ H` and `G.graphPower k` has no isolated vertices,
$\gamma_k^t(H) \le \gamma_k^t(G)$. -/
theorem totalDistDomNum_le_of_le [Fintype V] {G H : SimpleGraph V} {k : ℕ} (hle : G ≤ H)
    (hG : (G.graphPower k).HasNoIsolatedVertices) :
    H.totalDistDomNum k ≤ G.totalDistDomNum k :=
  totalDominationNumber_le_of_le (graphPower_mono hle le_rfl) hG

/-- Graph isomorphisms preserve the total distance `k`-domination number. -/
theorem Iso.totalDistDomNum_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.totalDistDomNum k = H.totalDistDomNum k :=
  PaperLib.SimpleGraph.Iso.totalDominationNumber_eq (e.graphPower k)

/-- For `1 ≤ k`, the total distance `k`-domination number of any nontrivial complete graph is
`2`. -/
theorem totalDistDomNum_top [Fintype V] [Nontrivial V] {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph V).totalDistDomNum k = 2 := by
  rw [totalDistDomNum_def, graphPower_top hk, totalDominationNumber_top]

/-- For `1 ≤ k`, the total distance `k`-domination number of any nontrivial star graph is `2`. -/
theorem totalDistDomNum_starGraph [Fintype V] [Nontrivial V] (r : V) {k : ℕ} (hk : 1 ≤ k) :
    (starGraph r).totalDistDomNum k = 2 := by
  refine le_antisymm ?_
    (two_le_totalDistDomNum_of_nonempty
      ((PaperLib.SimpleGraph.HasNoIsolatedVertices.starGraph r).graphPower_of_one_le hk))
  have h1 : ((starGraph r).graphPower 1).HasNoIsolatedVertices := by
    rw [graphPower_one]
    exact PaperLib.SimpleGraph.HasNoIsolatedVertices.starGraph r
  exact (totalDistDomNum_anti_k h1 hk).trans_eq
    (by rw [totalDistDomNum_one, totalDominationNumber_starGraph])

end TotalDistDomination

/-! ### 2. Descending $k$-Degree Sequences and Partial-Sum Bounds -/

section SortedDistDegreeSeqDesc

variable {V : Type*} [Fintype V]

/-- The **descending `k`-degree sequence** $d_k^0(G) \ge d_k^1(G) \ge \dots \ge d_k^{n-1}(G)$
of a finite simple graph `G`, obtained by sorting the `k`-degrees `(G.graphPower k).relDegree v
Finset.univ` in nonincreasing order via `Tuple.sortDesc`. -/
noncomputable def sortedDistDegreeSeqDesc (G : SimpleGraph V) (k : ℕ) :
    Fin (Fintype.card V) → ℕ :=
  ((fun v ↦ (G.graphPower k).relDegree v Finset.univ) ∘ (Fintype.equivFin V).symm) ∘
    Tuple.sortDesc
      ((fun v ↦ (G.graphPower k).relDegree v Finset.univ) ∘ (Fintype.equivFin V).symm)

/-- Definitional unfolding of `SimpleGraph.sortedDistDegreeSeqDesc`. -/
lemma sortedDistDegreeSeqDesc_def (G : SimpleGraph V) (k : ℕ) :
    G.sortedDistDegreeSeqDesc k =
      ((fun v ↦ (G.graphPower k).relDegree v Finset.univ) ∘ (Fintype.equivFin V).symm) ∘
        Tuple.sortDesc
          ((fun v ↦ (G.graphPower k).relDegree v Finset.univ) ∘ (Fintype.equivFin V).symm) :=
  rfl

/-- `G.sortedDistDegreeSeqDesc k` is independent of the vertex enumeration
`e : V ≃ Fin (Fintype.card V)`. -/
theorem sortedDistDegreeSeqDesc_eq_comp_sortDesc (G : SimpleGraph V) (k : ℕ)
    (e : V ≃ Fin (Fintype.card V)) :
    G.sortedDistDegreeSeqDesc k =
      ((fun v ↦ (G.graphPower k).relDegree v Finset.univ) ∘ e.symm) ∘
        Tuple.sortDesc ((fun v ↦ (G.graphPower k).relDegree v Finset.univ) ∘ e.symm) := by
  let f : V → ℕ := fun v ↦ (G.graphPower k).relDegree v Finset.univ
  have heq : f ∘ e.symm =
      (f ∘ (Fintype.equivFin V).symm) ∘ (e.symm.trans (Fintype.equivFin V)) := by
    ext i; simp [f]
  rw [sortedDistDegreeSeqDesc_def,
    show (fun v ↦ (G.graphPower k).relDegree v Finset.univ) = f from rfl, heq,
    Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc]

/-- The descending `k`-degree sequence of a finite graph is antitone (nonincreasing). -/
theorem antitone_sortedDistDegreeSeqDesc (G : SimpleGraph V) (k : ℕ) :
    Antitone (G.sortedDistDegreeSeqDesc k) := by
  rw [sortedDistDegreeSeqDesc_def]
  exact Tuple.antitone_sortDesc _

/-- On a nonempty finite graph, the leading entry of `G.sortedDistDegreeSeqDesc k` equals the
maximum `k`-degree `(G.graphPower k).maxDegree`. -/
theorem sortedDistDegreeSeqDesc_zero_eq_maxDegree [Nonempty V] (G : SimpleGraph V) (k : ℕ)
    [DecidableRel (G.graphPower k).Adj] :
    G.sortedDistDegreeSeqDesc k 0 = (G.graphPower k).maxDegree := by
  refine le_antisymm ?_ ?_
  · rw [sortedDistDegreeSeqDesc_def, Function.comp_apply, Function.comp_apply, relDegree_univ]
    exact (G.graphPower k).degree_le_maxDegree _
  · obtain ⟨v, hv⟩ := (G.graphPower k).exists_maximal_degree_vertex
    let e := Fintype.equivFin V
    let σ := Tuple.sortDesc ((fun w ↦ (G.graphPower k).relDegree w Finset.univ) ∘ e.symm)
    let i : Fin (Fintype.card V) := σ.symm (e v)
    have hle : G.sortedDistDegreeSeqDesc k i ≤ G.sortedDistDegreeSeqDesc k 0 :=
      G.antitone_sortedDistDegreeSeqDesc k (Fin.zero_le i)
    have hiv : (Fintype.equivFin V).symm (σ i) = v := by simp [e, i]
    have hi : G.sortedDistDegreeSeqDesc k i = (G.graphPower k).maxDegree := by
      rw [sortedDistDegreeSeqDesc_def]
      change (G.graphPower k).relDegree ((Fintype.equivFin V).symm (σ i)) Finset.univ =
        (G.graphPower k).maxDegree
      rw [hiv, relDegree_univ, hv]
    exact hi ▸ hle

private lemma sum_subset_le_sum_filter_lt_of_antitone {n : ℕ} {f : Fin n → ℕ}
    (hf : Antitone f) (I : Finset (Fin n)) :
    ∑ i ∈ I, f i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < I.card), f j := by
  classical
  let J : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.val < I.card)
  change ∑ i ∈ I, f i ≤ ∑ j ∈ J, f j
  have hI_le : I.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  have hJ_card : J.card = I.card := by
    have hbij : J.card = (Finset.univ : Finset (Fin I.card)).card :=
      Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun x _ ↦ ⟨⟨x.val, x.isLt.trans_le hI_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
    simpa [Finset.card_fin] using hbij
  have hcard_sdiff : (I \ J).card = (J \ I).card := by
    have h1 := Finset.card_sdiff_add_card_inter I J
    have h2 := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm] at h2
    omega
  have hsdiff_le : ∑ i ∈ I \ J, f i ≤ ∑ j ∈ J \ I, f j := by
    rcases (I \ J).eq_empty_or_nonempty with hIJ | ⟨i₀, hi₀⟩
    · have hJI : J \ I = ∅ := Finset.card_eq_zero.mp (hcard_sdiff ▸ by simp [hIJ])
      simp [hIJ, hJI]
    · have hi₀_ge : I.card ≤ i₀.val := by
        have hnot : i₀ ∉ J := (Finset.mem_sdiff.mp hi₀).2
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact hnot
      have hm_lt : I.card < n := lt_of_le_of_lt hi₀_ge i₀.isLt
      let m : Fin n := ⟨I.card, hm_lt⟩
      have hleft : ∑ i ∈ I \ J, f i ≤ ∑ _i ∈ I \ J, f m := by
        refine Finset.sum_le_sum fun i hi ↦ hf ?_
        have hnot : i ∉ J := (Finset.mem_sdiff.mp hi).2
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact Fin.mk_le_mk.mpr hnot
      have hright : ∑ _j ∈ J \ I, f m ≤ ∑ j ∈ J \ I, f j := by
        refine Finset.sum_le_sum fun j hj ↦ hf ?_
        have hjJ : j ∈ J := (Finset.mem_sdiff.mp hj).1
        have hj_lt : j.val < I.card := (Finset.mem_filter.mp hjJ).2
        exact Fin.mk_le_mk.mpr hj_lt.le
      calc ∑ i ∈ I \ J, f i
          ≤ ∑ _i ∈ I \ J, f m := hleft
        _ = (I \ J).card * f m := by simp
        _ = (J \ I).card * f m := by rw [hcard_sdiff]
        _ = ∑ _j ∈ J \ I, f m := by simp
        _ ≤ ∑ j ∈ J \ I, f j := hright
  have hsumI : ∑ i ∈ I \ J, f i + ∑ i ∈ I ∩ J, f i = ∑ i ∈ I, f i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I J)]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hsumJ : ∑ j ∈ J \ I, f j + ∑ j ∈ J ∩ I, f j = ∑ j ∈ J, f j := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter J I)]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [Finset.inter_comm] at hsumJ
  omega

/-- Partial-sum bound for `k`-degrees (filter form): the sum of `(G.graphPower k).relDegree v
Finset.univ` over any `S : Finset V` is at most the sum of the first `S.card` entries of
`G.sortedDistDegreeSeqDesc k`. -/
theorem sum_relDegree_le_sum_filter_sortedDistDegreeSeqDesc (G : SimpleGraph V) (k : ℕ)
    (S : Finset V) :
    ∑ v ∈ S, (G.graphPower k).relDegree v Finset.univ ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < S.card),
        G.sortedDistDegreeSeqDesc k i := by
  let e := Fintype.equivFin V
  let σ := Tuple.sortDesc ((fun v ↦ (G.graphPower k).relDegree v Finset.univ) ∘ e.symm)
  let emb : V ↪ Fin (Fintype.card V) := (e.trans σ.symm).toEmbedding
  let I : Finset (Fin (Fintype.card V)) := S.map emb
  have hI_card : I.card = S.card := Finset.card_map emb
  have hsum_eq : ∑ i ∈ I, G.sortedDistDegreeSeqDesc k i =
      ∑ v ∈ S, (G.graphPower k).relDegree v Finset.univ := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [sortedDistDegreeSeqDesc_def]
    simp [emb, e, σ]
  rw [← hsum_eq, ← hI_card]
  exact sum_subset_le_sum_filter_lt_of_antitone (G.antitone_sortedDistDegreeSeqDesc k) I

/-- Partial-sum bound for `k`-degrees (`if`-sum form): the sum of
`(G.graphPower k).relDegree v Finset.univ` over any `S : Finset V` is bounded by the prefix sum of
`G.sortedDistDegreeSeqDesc k` up to `S.card`. -/
theorem sum_relDegree_le_sum_sortedDistDegreeSeqDesc (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    ∑ v ∈ S, (G.graphPower k).relDegree v Finset.univ ≤
      ∑ i : Fin (Fintype.card V), if i.val < S.card then G.sortedDistDegreeSeqDesc k i else 0 := by
  rw [← Finset.sum_filter]
  exact G.sum_relDegree_le_sum_filter_sortedDistDegreeSeqDesc k S

/-- Partial-sum bound for `k`-degrees (`Fin S.card` form): the sum of
`(G.graphPower k).relDegree v Finset.univ` over any `S : Finset V` is at most
`∑ i : Fin S.card, G.sortedDistDegreeSeqDesc k ⟨i.val, _⟩`. -/
theorem sum_relDegree_le_sum_fin_sortedDistDegreeSeqDesc (G : SimpleGraph V) (k : ℕ)
    (S : Finset V) :
    ∑ v ∈ S, (G.graphPower k).relDegree v Finset.univ ≤
      ∑ i : Fin S.card, G.sortedDistDegreeSeqDesc k ⟨i.val, i.isLt.trans_le S.card_le_univ⟩ := by
  refine (G.sum_relDegree_le_sum_filter_sortedDistDegreeSeqDesc k S).trans_eq ?_
  refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨⟨i.val, i.isLt.trans_le S.card_le_univ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    (fun _ _ ↦ rfl)

end SortedDistDegreeSeqDesc

/-! ### 3. Metric Antitonicity and Tree Diameter--Radius Bounds -/

section TreeMetricBounds

variable {V : Type*}

/-- Eccentricity is antitone with respect to spanning supergraphs (`H ≤ G`). -/
@[gcongr]
lemma eccent_anti {H G : SimpleGraph V} (hHG : H ≤ G) (v : V) :
    G.eccent v ≤ H.eccent v := by
  simp only [eccent_def]
  exact iSup_mono fun w ↦ edist_anti hHG

/-- Graph radius is antitone with respect to spanning supergraphs (`H ≤ G`). -/
@[gcongr]
lemma radius_anti {H G : SimpleGraph V} (hHG : H ≤ G) : G.radius ≤ H.radius := by
  rw [radius_eq_iInf_iSup_edist, radius_eq_iInf_iSup_edist]
  exact iInf_mono fun v ↦ iSup_mono fun w ↦ edist_anti hHG

/-- Integer-valued graph radius is antitone under spanning supergraphs (`H ≤ G`) when `V` is finite
and `H` is connected. -/
theorem Connected.radius_toNat_anti [Finite V] {H G : SimpleGraph V} (hH : H.Connected)
    (hHG : H ≤ G) : G.radius.toNat ≤ H.radius.toNat := by
  have : Nonempty V := hH.nonempty
  exact ENat.toNat_le_toNat (radius_anti hHG) (radius_ne_top_iff.mpr hH)

private lemma dist_ordered_on_uniquePath {T : SimpleGraph V} (hT : T.IsTree) {x y a b : V}
    (ha : a ∈ (hT.uniquePath x y).support) (hb : b ∈ (hT.uniquePath x y).support)
    (hle : T.dist x a ≤ T.dist x b) :
    T.dist x a + T.dist a b = T.dist x b ∧ T.dist a b + T.dist b y = T.dist a y := by
  have haxy := hT.dist_add_dist_eq_of_mem_uniquePath_support ha
  have hbxy := hT.dist_add_dist_eq_of_mem_uniquePath_support hb
  have ha_mem : a ∈ ((hT.uniquePath x b).append (hT.uniquePath b y)).support := by
    rwa [hT.uniquePath_append_of_mem_support hb]
  have hxab : T.dist x a + T.dist a b = T.dist x b := by
    rcases (Walk.mem_support_append_iff _ _).mp ha_mem with h1 | h2
    · exact hT.dist_add_dist_eq_of_mem_uniquePath_support h1
    · have hbay := hT.dist_add_dist_eq_of_mem_uniquePath_support h2
      have hcomm : T.dist b a = T.dist a b := dist_comm
      omega
  exact ⟨hxab, by omega⟩

/-- On any finite tree $T$, $2\,\mathrm{rad}(T) \le \mathrm{diam}(T) + 1$ in $\mathbb{N}$. -/
theorem IsTree.two_mul_radius_toNat_le_diam_add_one [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : 2 * T.radius.toNat ≤ T.diam + 1 := by
  have : Nonempty V := hT.connected.nonempty
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
  let p : T.Walk x y := hT.uniquePath x y
  have hp_len : p.length = T.diam := (hT.uniquePath_length_eq_dist x y).trans hxy
  let k : ℕ := T.diam / 2
  have hk_le : k ≤ p.length := by rw [hp_len]; exact Nat.div_le_self T.diam 2
  let m : V := p.getVert k
  have hm_supp : m ∈ (hT.uniquePath x y).support := Walk.getVert_mem_support p k
  have hxm_le : T.dist x m ≤ k := by
    have htake : (p.take k).length = k := by rw [Walk.take_length, min_eq_left hk_le]
    exact (dist_le (p.take k)).trans_eq htake
  have hmy_le : T.dist m y ≤ T.diam - k := by
    have hdrop : (p.drop k).length = T.diam - k := by rw [Walk.drop_length, hp_len]
    exact (dist_le (p.drop k)).trans_eq hdrop
  have htri_xy : T.dist x y ≤ T.dist x m + T.dist m y := hT.connected.dist_triangle
  have _hk_le_diam : k ≤ T.diam := hp_len ▸ hk_le
  have hxm : T.dist x m = k := by omega
  have _hmy : T.dist m y = T.diam - k := by omega
  let H := hT.pathSubgraph x y
  have hH : H.IsSubtree := hT.isSubtree_pathSubgraph x y
  have hm_H : m ∈ H.verts := hT.mem_verts_pathSubgraph_iff.mpr hm_supp
  have hecc : T.eccent m ≤ (((T.diam + 1) / 2 : ℕ) : ℕ∞) := by
    rw [eccent_le_iff]
    intro z
    rw [← (hT.connected m z).coe_dist_eq_edist, Nat.cast_le]
    set p₀ := hT.nearestSubtreeVertex hH z
    have hp₀_supp : p₀.1 ∈ (hT.uniquePath x y).support := hT.mem_verts_pathSubgraph_iff.mp p₀.2
    have hzx : T.dist z x = T.dist z p₀.1 + T.dist p₀.1 x :=
      hT.nearestSubtreeVertex_spec hH z ⟨x, hT.left_mem_verts_pathSubgraph x y⟩
    have hzy : T.dist z y = T.dist z p₀.1 + T.dist p₀.1 y :=
      hT.nearestSubtreeVertex_spec hH z ⟨y, hT.right_mem_verts_pathSubgraph x y⟩
    have hzm : T.dist z m = T.dist z p₀.1 + T.dist p₀.1 m :=
      hT.nearestSubtreeVertex_spec hH z ⟨m, hm_H⟩
    have hzx_le : T.dist z x ≤ T.diam := dist_le_diam hed
    have hzy_le : T.dist z y ≤ T.diam := dist_le_diam hed
    have hcomm_xp : T.dist p₀.1 x = T.dist x p₀.1 := dist_comm
    have hcomm_mz : T.dist m z = T.dist z m := dist_comm
    have hcomm_mp : T.dist m p₀.1 = T.dist p₀.1 m := dist_comm
    rcases le_total (T.dist x p₀.1) (T.dist x m) with hle | hle
    · obtain ⟨_, hpm_y⟩ := dist_ordered_on_uniquePath hT hp₀_supp hm_supp hle
      omega
    · obtain ⟨hxm_p, _⟩ := dist_ordered_on_uniquePath hT hm_supp hp₀_supp hle
      omega
  have hrad_le : T.radius ≤ (((T.diam + 1) / 2 : ℕ) : ℕ∞) := radius_le_eccent.trans hecc
  have htoNat : T.radius.toNat ≤ (T.diam + 1) / 2 := by
    simpa [ENat.toNat_natCast] using ENat.toNat_le_toNat hrad_le (ENat.natCast_ne_top _)
  omega

/-- Single-vertex $k$-domination cap along a geodesic path in a tree: for any vertices
`u, v, q` in a tree `T`, at most `2 * k` vertices on `(hT.uniquePath u v).support` lie at
distance `1 ≤ T.dist q w ≤ k` from `q`. -/
theorem IsTree.card_distDom_support_le_two_mul {T : SimpleGraph V} (hT : T.IsTree) (u v q : V)
    (k : ℕ) (Q : Finset V) (hQP : ∀ w ∈ Q, w ∈ (hT.uniquePath u v).support)
    (hQk : ∀ w ∈ Q, 1 ≤ T.dist q w ∧ T.dist q w ≤ k) : Q.card ≤ 2 * k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hQ_empty : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
      have := hQk w hw
      omega
    simp [hQ_empty]
  · have hinj : Set.InjOn (T.dist u) (Q : Set V) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have hs₁ := hQP w₁ (Finset.mem_coe.mp hw₁)
      have hs₂ := hQP w₂ (Finset.mem_coe.mp hw₂)
      obtain ⟨hadd, _⟩ := dist_ordered_on_uniquePath hT hs₁ hs₂ heq.le
      have hzero : T.dist w₁ w₂ = 0 := by omega
      exact hT.connected.dist_eq_zero_iff.mp hzero
    let H := hT.pathSubgraph u v
    have hH : H.IsSubtree := hT.isSubtree_pathSubgraph u v
    set p := hT.nearestSubtreeVertex hH q
    have hp_supp : p.1 ∈ (hT.uniquePath u v).support := hT.mem_verts_pathSubgraph_iff.mp p.2
    have hsplit : ∀ w ∈ Q,
        T.dist q w = T.dist q p.1 + T.dist p.1 w ∧
          (T.dist u w + T.dist p.1 w = T.dist u p.1 ∨
            T.dist u w = T.dist u p.1 + T.dist p.1 w) := by
      intro w hw
      have hqw := hT.nearestSubtreeVertex_spec hH q
        ⟨w, hT.mem_verts_pathSubgraph_iff.mpr (hQP w hw)⟩
      have hw_supp := hQP w hw
      refine ⟨hqw, ?_⟩
      rcases le_total (T.dist u w) (T.dist u p.1) with hle | hle
      · obtain ⟨hadd, _⟩ := dist_ordered_on_uniquePath hT hw_supp hp_supp hle
        have hcomm : T.dist w p.1 = T.dist p.1 w := dist_comm
        exact Or.inl (by omega)
      · obtain ⟨hadd, _⟩ := dist_ordered_on_uniquePath hT hp_supp hw_supp hle
        exact Or.inr (by omega)
    rw [← Finset.card_image_of_injOn hinj]
    by_cases hqp : q = p.1
    · let target : Finset ℕ :=
        (Finset.Icc 1 k).image (fun j ↦ T.dist u p.1 - j) ∪
          (Finset.Icc 1 k).image (fun j ↦ T.dist u p.1 + j)
      have hsub : Q.image (T.dist u) ⊆ target := by
        intro d hd
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hqw, hsplit_w⟩ := hsplit w hw
        have hw_k := hQk w hw
        have hpw_ge : 1 ≤ T.dist p.1 w := by
          have hqp0 : T.dist q p.1 = 0 := by rw [hqp, dist_self]
          omega
        have hpw_le : T.dist p.1 w ≤ k := by omega
        have hmem_Icc : T.dist p.1 w ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hpw_ge, hpw_le⟩
        rcases hsplit_w with hsub_w | hadd_w
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨T.dist p.1 w, hmem_Icc, by omega⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨T.dist p.1 w, hmem_Icc, hadd_w.symm⟩)
      have hcard_target : target.card ≤ 2 * k := by
        calc target.card
            ≤ ((Finset.Icc 1 k).image (fun j ↦ T.dist u p.1 - j)).card +
                ((Finset.Icc 1 k).image (fun j ↦ T.dist u p.1 + j)).card :=
              Finset.card_union_le _ _
          _ ≤ (Finset.Icc 1 k).card + (Finset.Icc 1 k).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * k := by rw [Nat.card_Icc]; omega
      exact (Finset.card_le_card hsub).trans hcard_target
    · have hqp_pos : 1 ≤ T.dist q p.1 := hT.connected.pos_dist_of_ne hqp
      let target : Finset ℕ := insert (T.dist u p.1)
        ((Finset.Icc 1 (k - 1)).image (fun j ↦ T.dist u p.1 - j) ∪
          (Finset.Icc 1 (k - 1)).image (fun j ↦ T.dist u p.1 + j))
      have hsub : Q.image (T.dist u) ⊆ target := by
        intro d hd
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hqw, hsplit_w⟩ := hsplit w hw
        have hw_k := hQk w hw
        have hpw_le : T.dist p.1 w ≤ k - 1 := by omega
        rcases Nat.eq_zero_or_pos (T.dist p.1 w) with h0 | hpos
        · have hwp : w = p.1 := (hT.connected.dist_eq_zero_iff.mp h0).symm
          rw [hwp]
          exact Finset.mem_insert_self _ _
        · have hmem_Icc : T.dist p.1 w ∈ Finset.Icc 1 (k - 1) :=
            Finset.mem_Icc.mpr ⟨hpos, hpw_le⟩
          refine Finset.mem_insert_of_mem ?_
          rcases hsplit_w with hsub_w | hadd_w
          · exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨T.dist p.1 w, hmem_Icc, by omega⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨T.dist p.1 w, hmem_Icc, hadd_w.symm⟩)
      have hcard_target : target.card ≤ 2 * k := by
        calc target.card
            ≤ ((Finset.Icc 1 (k - 1)).image (fun j ↦ T.dist u p.1 - j) ∪
                (Finset.Icc 1 (k - 1)).image (fun j ↦ T.dist u p.1 + j)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (((Finset.Icc 1 (k - 1)).image (fun j ↦ T.dist u p.1 - j)).card +
                ((Finset.Icc 1 (k - 1)).image (fun j ↦ T.dist u p.1 + j)).card) + 1 :=
              Nat.add_le_add_right (Finset.card_union_le _ _) 1
          _ ≤ ((Finset.Icc 1 (k - 1)).card + (Finset.Icc 1 (k - 1)).card) + 1 :=
              Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
          _ ≤ 2 * k := by rw [Nat.card_Icc]; omega
      exact (Finset.card_le_card hsub).trans hcard_target

end TreeMetricBounds

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- On $P_4$, the pair $\{1, 2\}$ is a total distance $2$-dominating set. -/
theorem isTotalDistDominatingSet_two_pathGraph_four :
    (pathGraph 4).IsTotalDistDominatingSet 2 ({1, 2} : Set (Fin 4)) := by
  rw [isTotalDistDominatingSet_iff]
  intro v
  fin_cases v
  · exact ⟨1, by simp, by decide, by simp [edist_pathGraph]⟩
  · exact ⟨2, by simp, by decide, by simp [edist_pathGraph]⟩
  · exact ⟨1, by simp, by decide, by simp [edist_pathGraph]⟩
  · exact ⟨2, by simp, by decide, by simp [edist_pathGraph]⟩

/-- Negative witness: $\emptyset$ is not total distance $2$-dominating in $P_4$. -/
theorem not_isTotalDistDominatingSet_two_pathGraph_four_empty :
    ¬ (pathGraph 4).IsTotalDistDominatingSet 2 (∅ : Set (Fin 4)) := by
  simp

/-- Exact total distance $2$-domination number of $P_4$: $\gamma_2^t(P_4) = 2$. -/
theorem totalDistDomNum_pathGraph_four_two : (pathGraph 4).totalDistDomNum 2 = 2 := by
  refine le_antisymm ?_ ?_
  · have hS : (pathGraph 4).IsTotalDistDominatingSet 2
        (({(1 : Fin 4), 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      simpa using isTotalDistDominatingSet_two_pathGraph_four
    exact (totalDistDomNum_le_of_isTotalDistDominatingSet hS).trans_eq (by decide)
  · exact two_le_totalDistDomNum_of_nonempty
      isTotalDistDominatingSet_two_pathGraph_four.hasNoIsolatedVertices_graphPower

/-- Concrete $2$-degree sequence witness on $P_4$: $d_2^0(P_4) = 3$. -/
theorem sortedDistDegreeSeqDesc_pathGraph_four_two_zero :
    (pathGraph 4).sortedDistDegreeSeqDesc 2 0 = 3 := by
  classical
  rw [sortedDistDegreeSeqDesc_zero_eq_maxDegree]
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := ((pathGraph 4).graphPower 2).exists_maximal_degree_vertex
    have hlt := ((pathGraph 4).graphPower 2).degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt
    omega
  · have hle := ((pathGraph 4).graphPower 2).degree_le_maxDegree (1 : Fin 4)
    rw [← relDegree_univ, relDegree_eq_card_filter] at hle
    have hfilt : Finset.univ.filter (((pathGraph 4).graphPower 2).Adj (1 : Fin 4)) =
        ({0, 2, 3} : Finset (Fin 4)) := by
      ext w
      fin_cases w <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphPower_adj, edist_pathGraph,
          Finset.mem_insert, Finset.mem_singleton] <;> decide
    rw [hfilt] at hle
    exact le_trans (by decide) hle

/-- Concrete witness on $K_{1, 3}$: $\gamma_2^t(K_{1, 3}) = 2$. -/
theorem totalDistDomNum_starGraph_fin_four_two :
    (starGraph (0 : Fin 4)).totalDistDomNum 2 = 2 :=
  totalDistDomNum_starGraph 0 (by decide)

end Witnesses

end SimpleGraph
