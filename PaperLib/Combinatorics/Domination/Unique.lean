module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.Irredundance.Basic

/-!
# Exterior Private Neighborhood Finsets, Unique Domination, and Perfect Domination

Foundational theory of exterior private neighborhood finsets (built on
`PaperLib.SimpleGraph.extPrivateNeighborSet` from
`PaperLib.Combinatorics.SimpleGraph.Irredundance.Basic`), minimum and unique minimum dominating
sets, 2-packing lower bounds, the Fischermann–Rautenbach–Volkmann private-neighbor lower bound,
perfect (efficient) domination, and Fischermann's conjectured edge bound for uniquely dominatable
graphs on canonical Mathlib `SimpleGraph` carriers.

## Main declarations

- **Exterior private neighborhood finsets**: `SimpleGraph.extPrivateNeighborFinset`,
  `SimpleGraph.coe_extPrivateNeighborFinset`, `SimpleGraph.mem_extPrivateNeighborFinset`,
  `SimpleGraph.extPrivateNeighborFinset_disjoint_of_ne`,
  `SimpleGraph.extPrivateNeighborFinset_disjoint_self`.
- **Minimum and unique minimum dominating sets**: `SimpleGraph.IsMinDominatingSet`,
  `SimpleGraph.isMinDominatingSet_def`, `SimpleGraph.isMinDominatingSet_iff`,
  `SimpleGraph.IsMinDominatingSet.isDominatingSet`, `SimpleGraph.IsMinDominatingSet.card_eq`,
  `SimpleGraph.exists_isMinDominatingSet`, `SimpleGraph.Iso.isMinDominatingSet_map_iff`,
  `SimpleGraph.IsUniqueMinDominatingSet`, `SimpleGraph.isUniqueMinDominatingSet_def`,
  `SimpleGraph.isUniqueMinDominatingSet_iff`,
  `SimpleGraph.IsUniqueMinDominatingSet.isMinDominatingSet`,
  `SimpleGraph.IsUniqueMinDominatingSet.unique`,
  `SimpleGraph.isUniqueMinDominatingSet_iff_dominatingSetsOfCard_eq_singleton`,
  `SimpleGraph.Iso.isUniqueMinDominatingSet_map_iff`,
  `SimpleGraph.HasUniqueMinDominatingSet`, `SimpleGraph.hasUniqueMinDominatingSet_def`,
  `SimpleGraph.hasUniqueMinDominatingSet_iff_exists_isUniqueMinDominatingSet`,
  `SimpleGraph.hasUniqueMinDominatingSet_iff_dominationCount_eq_one`,
  `SimpleGraph.Iso.hasUniqueMinDominatingSet_iff`.
- **2-packing lower bound and pigeonhole helpers**:
  `SimpleGraph.card_le_dominationNumber_of_pairwiseDisjoint_closedNeighborSet`,
  `SimpleGraph.existsUnique_mem_closedNeighborSet_of_isDominatingSet_of_card_eq`,
  `SimpleGraph.existsUnique_mem_of_mem_isDominatingSet_of_card_eq`.
- **Fischermann–Rautenbach–Volkmann private-neighbor theorem**:
  `SimpleGraph.two_le_card_extPrivateNeighborFinset_of_isUniqueMinDominatingSet`,
  `SimpleGraph.three_mul_dominationNumber_le_card_of_hasUniqueMinDominatingSet`.
- **Perfect domination**: `SimpleGraph.IsPerfectDominatingSet`,
  `SimpleGraph.isPerfectDominatingSet_def`, `SimpleGraph.isPerfectDominatingSet_iff`,
  `SimpleGraph.isPerfectDominatingSet_iff_pairwiseDisjoint_closedNeighborSet`,
  `SimpleGraph.IsPerfectDominatingSet.isMinDominatingSet`,
  `SimpleGraph.isPerfectDominatingSet_iff_sum_degree_eq`,
  `SimpleGraph.isPerfectDominatingSet_iff_isMinDominatingSet_and_sum_degree_eq`,
  `SimpleGraph.Iso.isPerfectDominatingSet_map_iff`, `SimpleGraph.IsPerfectlyDominated`,
  `SimpleGraph.isPerfectlyDominated_def`, `SimpleGraph.isPerfectlyDominated_iff`,
  `SimpleGraph.Iso.isPerfectlyDominated_iff`,
  `SimpleGraph.isPerfectlyDominated_of_dominationNumber_eq_one`.
- **Fischermann's bound and conjecture**: `SimpleGraph.fischermannBound`,
  `SimpleGraph.fischermannBound_def`, `SimpleGraph.two_mul_fischermannBound_of_three_mul_le`,
  `SimpleGraph.two_mul_fischermannBound_three_mul_add`, `SimpleGraph.FischermannConjecture`,
  `SimpleGraph.fischermannConjecture_def`.
- **Nontrivial witnesses**: `SimpleGraph.uniqueDomPathThreeGraph`,
  `SimpleGraph.uniqueDomPathThreeGraph_adj`,
  `SimpleGraph.uniqueDomPathThreeGraph_hasUniqueMinDominatingSet`,
  `SimpleGraph.uniqueDomPathThreeGraph_isPerfectDominatingSet_one`,
  `SimpleGraph.uniqueDomPathThreeGraph_card_extPrivateNeighborFinset_one`,
  `SimpleGraph.not_hasUniqueMinDominatingSet_top_fin_two`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Exterior Private Neighborhood Finsets -/

section PrivateNeighborhoods

variable {V : Type*}

/-- The external `S`-private neighborhood $\mathrm{epn}(v, S)$ of `v` relative to a finset `S` as a
`Finset V`. -/
noncomputable def extPrivateNeighborFinset [Fintype V] (G : SimpleGraph V)
    (v : V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun u : V ↦
    u ∈ PaperLib.SimpleGraph.extPrivateNeighborSet G v (S : Set V)

@[simp, norm_cast]
lemma coe_extPrivateNeighborFinset [Fintype V] (G : SimpleGraph V) (v : V)
    (S : Finset V) :
    (G.extPrivateNeighborFinset v S : Set V) =
      PaperLib.SimpleGraph.extPrivateNeighborSet G v (S : Set V) := by
  classical ext u; simp [extPrivateNeighborFinset]

@[simp, grind =]
lemma mem_extPrivateNeighborFinset [Fintype V] (G : SimpleGraph V) (v : V)
    (S : Finset V) (u : V) :
    u ∈ G.extPrivateNeighborFinset v S ↔
      u ∉ S ∧ G.Adj v u ∧ ∀ w ∈ S, w ≠ v → ¬ G.Adj w u := by
  rw [← Finset.mem_coe, coe_extPrivateNeighborFinset,
    PaperLib.SimpleGraph.mem_extPrivateNeighborSet]
  simp

/-- Exterior private neighborhood finsets of distinct vertices `v₁ ∈ S` and `v₂` are disjoint. -/
theorem extPrivateNeighborFinset_disjoint_of_ne [Fintype V] (G : SimpleGraph V)
    {v₁ v₂ : V} (S : Finset V) (hv₁ : v₁ ∈ S) (hne : v₁ ≠ v₂) :
    Disjoint (G.extPrivateNeighborFinset v₁ S) (G.extPrivateNeighborFinset v₂ S) := by
  rw [← Finset.disjoint_coe, coe_extPrivateNeighborFinset, coe_extPrivateNeighborFinset]
  exact PaperLib.SimpleGraph.disjoint_extPrivateNeighborSet hv₁ hne

/-- Every exterior private neighborhood finset is disjoint from `S`. -/
theorem extPrivateNeighborFinset_disjoint_self [Fintype V] (G : SimpleGraph V)
    (v : V) (S : Finset V) : Disjoint (G.extPrivateNeighborFinset v S) S := by
  rw [Finset.disjoint_left]
  intro u hu huS
  exact ((G.mem_extPrivateNeighborFinset v S u).mp hu).1 huS

end PrivateNeighborhoods

/-! ### 2. Minimum Dominating Sets and Uniquely Dominatable Graphs -/

section UniqueDomination

variable {V W : Type*}

/-- A finset `D` is a **minimum dominating set** ($\gamma$-set) of a finite graph `G` if `D`
dominates `G` and has cardinality $\gamma(G)$. -/
def IsMinDominatingSet [Fintype V] (G : SimpleGraph V) (D : Finset V) : Prop :=
  G.IsDominatingSet (D : Set V) ∧ D.card = G.dominationNumber

lemma isMinDominatingSet_def [Fintype V] (G : SimpleGraph V) (D : Finset V) :
    G.IsMinDominatingSet D ↔ G.IsDominatingSet (D : Set V) ∧ D.card = G.dominationNumber := Iff.rfl

@[grind =]
lemma isMinDominatingSet_iff [Fintype V] (G : SimpleGraph V) (D : Finset V) :
    G.IsMinDominatingSet D ↔ G.IsDominatingSet (D : Set V) ∧ D.card = G.dominationNumber := Iff.rfl

lemma IsMinDominatingSet.isDominatingSet [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsMinDominatingSet D) : G.IsDominatingSet (D : Set V) := hD.1

lemma IsMinDominatingSet.card_eq [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsMinDominatingSet D) : D.card = G.dominationNumber := hD.2

/-- Every finite graph admits a minimum dominating set. -/
theorem exists_isMinDominatingSet [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset V, G.IsMinDominatingSet D :=
  G.exists_isDominatingSet_card_eq_dominationNumber

lemma Iso.isMinDominatingSet_map_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (D : Finset V) :
    H.IsMinDominatingSet (D.map e.toEquiv.toEmbedding) ↔ G.IsMinDominatingSet D := by
  have himg : ((D.map e.toEquiv.toEmbedding : Finset W) : Set W) = e '' (D : Set V) := by
    simp [Finset.coe_map]
  rw [isMinDominatingSet_iff, isMinDominatingSet_iff, himg, e.isDominatingSet_image_iff,
    Finset.card_map, e.dominationNumber_eq]

/-- A finset `D` is the **unique minimum dominating set** of `G` if `D` is a minimum dominating
set and every minimum dominating set of `G` equals `D`. -/
def IsUniqueMinDominatingSet [Fintype V] (G : SimpleGraph V) (D : Finset V) : Prop :=
  G.IsMinDominatingSet D ∧ ∀ K : Finset V, G.IsMinDominatingSet K → K = D

lemma isUniqueMinDominatingSet_def [Fintype V] (G : SimpleGraph V) (D : Finset V) :
    G.IsUniqueMinDominatingSet D ↔
      G.IsMinDominatingSet D ∧ ∀ K : Finset V, G.IsMinDominatingSet K → K = D := Iff.rfl

@[grind =]
lemma isUniqueMinDominatingSet_iff [Fintype V] (G : SimpleGraph V) (D : Finset V) :
    G.IsUniqueMinDominatingSet D ↔
      G.IsMinDominatingSet D ∧ ∀ K : Finset V, G.IsMinDominatingSet K → K = D := Iff.rfl

lemma IsUniqueMinDominatingSet.isMinDominatingSet [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsUniqueMinDominatingSet D) : G.IsMinDominatingSet D := hD.1

lemma IsUniqueMinDominatingSet.unique [Fintype V] {G : SimpleGraph V} {D K : Finset V}
    (hD : G.IsUniqueMinDominatingSet D) (hK : G.IsMinDominatingSet K) : K = D := hD.2 K hK

/-- `D` is the unique minimum dominating set of `G` iff the family of dominating sets of size
$\gamma(G)$ is the singleton `{D}`. -/
theorem isUniqueMinDominatingSet_iff_dominatingSetsOfCard_eq_singleton [Fintype V]
    (G : SimpleGraph V) (D : Finset V) :
    G.IsUniqueMinDominatingSet D ↔ G.dominatingSetsOfCard G.dominationNumber = {D} := by
  rw [isUniqueMinDominatingSet_iff, Finset.ext_iff]
  simp only [mem_dominatingSetsOfCard, Finset.mem_singleton, ← isMinDominatingSet_iff]
  exact ⟨fun ⟨hD, huniq⟩ K ↦ ⟨huniq K, fun h ↦ h ▸ hD⟩,
    fun h ↦ ⟨(h D).mpr rfl, fun K hK ↦ (h K).mp hK⟩⟩

lemma Iso.isUniqueMinDominatingSet_map_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (D : Finset V) :
    H.IsUniqueMinDominatingSet (D.map e.toEquiv.toEmbedding) ↔ G.IsUniqueMinDominatingSet D := by
  simp only [isUniqueMinDominatingSet_iff, e.isMinDominatingSet_map_iff]
  refine and_congr_right fun _ ↦ ⟨fun h K hK ↦ ?_, fun h L hL ↦ ?_⟩
  · have hmap := h (K.map e.toEquiv.toEmbedding) ((e.isMinDominatingSet_map_iff K).mpr hK)
    exact Finset.map_injective e.toEquiv.toEmbedding hmap
  · have hpre : G.IsMinDominatingSet (L.map e.symm.toEquiv.toEmbedding) :=
      (e.symm.isMinDominatingSet_map_iff L).mpr hL
    have heq := congrArg (Finset.map e.toEquiv.toEmbedding) (h _ hpre)
    simpa [Finset.map_map] using heq

/-- A finite graph `G` is **uniquely dominatable** (`HasUniqueMinDominatingSet`) if it has a
unique minimum dominating set. -/
def HasUniqueMinDominatingSet [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃! D : Finset V, G.IsMinDominatingSet D

lemma hasUniqueMinDominatingSet_def [Fintype V] (G : SimpleGraph V) :
    G.HasUniqueMinDominatingSet ↔ ∃! D : Finset V, G.IsMinDominatingSet D := Iff.rfl

lemma hasUniqueMinDominatingSet_iff_exists_isUniqueMinDominatingSet [Fintype V]
    (G : SimpleGraph V) :
    G.HasUniqueMinDominatingSet ↔ ∃ D : Finset V, G.IsUniqueMinDominatingSet D := Iff.rfl

/-- A finite graph `G` is uniquely dominatable iff $d(G, \gamma(G)) = 1$. -/
theorem hasUniqueMinDominatingSet_iff_dominationCount_eq_one [Fintype V] (G : SimpleGraph V) :
    G.HasUniqueMinDominatingSet ↔ G.dominationCount G.dominationNumber = 1 := by
  rw [hasUniqueMinDominatingSet_iff_exists_isUniqueMinDominatingSet, dominationCount_def,
    Finset.card_eq_one]
  exact exists_congr fun D ↦ G.isUniqueMinDominatingSet_iff_dominatingSetsOfCard_eq_singleton D

lemma Iso.hasUniqueMinDominatingSet_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.HasUniqueMinDominatingSet ↔ H.HasUniqueMinDominatingSet := by
  rw [hasUniqueMinDominatingSet_iff_dominationCount_eq_one,
    hasUniqueMinDominatingSet_iff_dominationCount_eq_one, e.dominationNumber_eq,
    e.dominationCount_eq]

end UniqueDomination

/-! ### 3. Pairwise-Disjoint Closed Neighborhoods (2-Packing Lower Bound) -/

section PackingLowerBound

variable {V : Type*}

/-- If `D` is a 2-packing (its closed neighborhoods are pairwise disjoint), then every dominating
set has size at least `|D|`, so $|D| \le \gamma(G)$. -/
theorem card_le_dominationNumber_of_pairwiseDisjoint_closedNeighborSet [Fintype V]
    {G : SimpleGraph V} {D : Finset V}
    (hD : (D : Set V).PairwiseDisjoint G.closedNeighborSet) :
    D.card ≤ G.dominationNumber := by
  classical
  obtain ⟨K, hK, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  have hmem : ∀ d ∈ D, ∃ k ∈ K, k ∈ G.closedNeighborSet d := fun d _ ↦ by
    rcases isDominatingSet_iff.mp hK d with hd | ⟨k, hkK, hdk⟩
    · exact ⟨d, hd, G.self_mem_closedNeighborSet d⟩
    · exact ⟨k, hkK, Or.inr hdk⟩
  choose f hfK hfn using hmem
  refine Finset.card_le_card_of_injOn (fun d ↦ if hd : d ∈ D then f d hd else d)
    (fun d hd ↦ by
      simp only [Finset.mem_coe] at hd ⊢
      simpa [hd] using hfK d hd)
    (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)
  simp only [Finset.mem_coe] at hd₁ hd₂
  simp only [hd₁, hd₂, ↓reduceDIte] at heq
  by_contra hne
  have hdisj := hD hd₁ hd₂ hne
  exact Set.disjoint_left.mp hdisj (hfn d₁ hd₁) (heq ▸ hfn d₂ hd₂)

/-- Pigeonhole helper for a dominating set `K` achieving the 2-packing bound `|K| = |D|`: each
closed neighborhood $N_G[d]$ for $d \in D$ meets `K` in a unique vertex. -/
theorem existsUnique_mem_closedNeighborSet_of_isDominatingSet_of_card_eq
    {G : SimpleGraph V} {D K : Finset V}
    (hD : (D : Set V).PairwiseDisjoint G.closedNeighborSet)
    (hK : G.IsDominatingSet (K : Set V)) (hcard : K.card = D.card)
    {d : V} (hd : d ∈ D) :
    ∃! k, k ∈ K ∧ k ∈ G.closedNeighborSet d := by
  classical
  have hnonempty : ∀ x ∈ D, (K.filter fun k ↦ k ∈ G.closedNeighborSet x).Nonempty := fun x _ ↦ by
    rcases isDominatingSet_iff.mp hK x with hx | ⟨k, hkK, hxk⟩
    · exact ⟨x, Finset.mem_filter.mpr ⟨hx, G.self_mem_closedNeighborSet x⟩⟩
    · exact ⟨k, Finset.mem_filter.mpr ⟨hkK, Or.inr hxk⟩⟩
  have hdisj : (D : Set V).PairwiseDisjoint (fun x ↦ K.filter fun k ↦ k ∈ G.closedNeighborSet x) :=
    fun x₁ hx₁ x₂ hx₂ hne ↦ Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦
      Set.disjoint_left.mp (hD hx₁ hx₂ hne) (Finset.mem_filter.mp hk₁).2
        (Finset.mem_filter.mp hk₂).2
  have hsub : D.biUnion (fun x ↦ K.filter fun k ↦ k ∈ G.closedNeighborSet x) ⊆ K :=
    Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
  have hsum_le : ∑ x ∈ D, (K.filter fun k ↦ k ∈ G.closedNeighborSet x).card ≤ D.card := by
    calc ∑ x ∈ D, (K.filter fun k ↦ k ∈ G.closedNeighborSet x).card
        = (D.biUnion fun x ↦ K.filter fun k ↦ k ∈ G.closedNeighborSet x).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ K.card := Finset.card_le_card hsub
      _ = D.card := hcard
  have hge_one : ∀ x ∈ D, 1 ≤ (K.filter fun k ↦ k ∈ G.closedNeighborSet x).card := fun x hx ↦
    Finset.card_pos.mpr (hnonempty x hx)
  have hsum_eq : ∑ x ∈ D, (K.filter fun k ↦ k ∈ G.closedNeighborSet x).card = ∑ _x ∈ D, 1 :=
    le_antisymm (by simpa using hsum_le) (Finset.sum_le_sum hge_one)
  have hcard_one : (K.filter fun k ↦ k ∈ G.closedNeighborSet d).card = 1 := by
    by_contra hne
    have hgt : 1 < (K.filter fun k ↦ k ∈ G.closedNeighborSet d).card :=
      lt_of_le_of_ne (hge_one d hd) (Ne.symm hne)
    have hlt := Finset.sum_lt_sum hge_one ⟨d, hd, hgt⟩
    omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard_one
  refine ⟨k, ?_, fun k' hk' ↦ ?_⟩
  · have hmem : k ∈ K.filter fun u ↦ u ∈ G.closedNeighborSet d := by rw [hk]; simp
    exact Finset.mem_filter.mp hmem
  · have hmem : k' ∈ K.filter fun u ↦ u ∈ G.closedNeighborSet d := Finset.mem_filter.mpr hk'
    rw [hk, Finset.mem_singleton] at hmem
    exact hmem

/-- Dual pigeonhole helper for a dominating set `K` achieving the 2-packing bound `|K| = |D|`:
every vertex $k \in K$ lies in the closed neighborhood $N_G[d]$ of a unique vertex $d \in D$. -/
theorem existsUnique_mem_of_mem_isDominatingSet_of_card_eq
    {G : SimpleGraph V} {D K : Finset V}
    (hD : (D : Set V).PairwiseDisjoint G.closedNeighborSet)
    (hK : G.IsDominatingSet (K : Set V)) (hcard : K.card = D.card)
    {k : V} (hk : k ∈ K) :
    ∃! d, d ∈ D ∧ k ∈ G.closedNeighborSet d := by
  classical
  have hdisj : (D : Set V).PairwiseDisjoint (fun x ↦ K.filter fun u ↦ u ∈ G.closedNeighborSet x) :=
    fun x₁ hx₁ x₂ hx₂ hne ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
      Set.disjoint_left.mp (hD hx₁ hx₂ hne) (Finset.mem_filter.mp hu₁).2
        (Finset.mem_filter.mp hu₂).2
  have hsub : D.biUnion (fun x ↦ K.filter fun u ↦ u ∈ G.closedNeighborSet x) ⊆ K :=
    Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
  have hcard_biUnion :
      (D.biUnion fun x ↦ K.filter fun u ↦ u ∈ G.closedNeighborSet x).card = K.card := by
    rw [Finset.card_biUnion hdisj]
    have hone : ∀ x ∈ D, (K.filter fun u ↦ u ∈ G.closedNeighborSet x).card = 1 := fun x hx ↦ by
      obtain ⟨u, hu, huniq⟩ :=
        existsUnique_mem_closedNeighborSet_of_isDominatingSet_of_card_eq hD hK hcard hx
      exact Finset.card_eq_one.mpr ⟨u, Finset.ext fun w ↦ by
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨huniq w, fun h ↦ h ▸ hu⟩⟩
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one, hcard]
  have heq : D.biUnion (fun x ↦ K.filter fun u ↦ u ∈ G.closedNeighborSet x) = K :=
    Finset.eq_of_subset_of_card_le hsub hcard_biUnion.ge
  have hk_in : k ∈ D.biUnion fun x ↦ K.filter fun u ↦ u ∈ G.closedNeighborSet x := heq.symm ▸ hk
  obtain ⟨d, hdD, hkd⟩ := Finset.mem_biUnion.mp hk_in
  refine ⟨d, ⟨hdD, (Finset.mem_filter.mp hkd).2⟩, fun d' ⟨hd'D, hkd'⟩ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hD hd'D hdD hne) hkd' (Finset.mem_filter.mp hkd).2

end PackingLowerBound

/-! ### 4. Fischermann–Rautenbach–Volkmann Private-Neighbor Theorem -/

section PrivateNeighborBound

variable {V : Type*}

/-- **Fischermann–Rautenbach–Volkmann private-neighbor theorem** (2003): in a finite graph without
isolated vertices, every vertex `v` of a unique minimum dominating set `D` has at least two
exterior private neighbors relative to `D`. -/
theorem two_le_card_extPrivateNeighborFinset_of_isUniqueMinDominatingSet [Fintype V]
    {G : SimpleGraph V} {D : Finset V}
    (hnoiso : ∀ v : V, ∃ u : V, G.Adj v u)
    (hD : G.IsUniqueMinDominatingSet D) {v : V} (hv : v ∈ D) :
    2 ≤ (G.extPrivateNeighborFinset v D).card := by
  classical
  by_contra hlt
  have hle1 : (G.extPrivateNeighborFinset v D).card ≤ 1 := by omega
  have hdom_swap : ∀ u : V, u ∉ D → G.Adj u v →
      (∀ w ∈ G.extPrivateNeighborFinset v D, w = u) →
      G.IsDominatingSet ((insert u (D.erase v) : Finset V) : Set V) := by
    intro u huD huv hcov
    refine isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hx
    obtain ⟨hxu, hxD'⟩ := hx
    by_cases hxv : x = v
    · exact ⟨u, by simp, hxv ▸ huv.symm⟩
    · have hxD : x ∉ D := fun h ↦ hxD' hxv h
      obtain ⟨w, hwD, hxw⟩ :=
        (isDominatingSet_iff.mp hD.isMinDominatingSet.isDominatingSet x).resolve_left hxD
      by_cases hwv : w = v
      · have hnotepn : x ∉ G.extPrivateNeighborFinset v D := fun hxepn ↦ hxu (hcov x hxepn)
        rw [mem_extPrivateNeighborFinset] at hnotepn
        push Not at hnotepn
        obtain ⟨z, hzD, hzv, hzx⟩ := hnotepn hxD (hwv ▸ hxw).symm
        exact ⟨z, by simp [hzv, hzD], hzx.symm⟩
      · exact ⟨w, by simp [hwv, hwD], hxw⟩
  have hcontra_swap : ∀ u : V, u ∉ D → G.Adj u v →
      (∀ w ∈ G.extPrivateNeighborFinset v D, w = u) → False := by
    intro u huD huv hcov
    let K : Finset V := insert u (D.erase v)
    have hKdom : G.IsDominatingSet (K : Set V) := hdom_swap u huD huv hcov
    have hu_not_erase : u ∉ D.erase v := fun h ↦ huD (Finset.mem_of_mem_erase h)
    have hKcard : K.card = G.dominationNumber := by
      have hpos : 0 < D.card := Finset.card_pos.mpr ⟨v, hv⟩
      rw [Finset.card_insert_of_notMem hu_not_erase, Finset.card_erase_of_mem hv,
        ← hD.isMinDominatingSet.card_eq]
      omega
    have hKD : K = D := hD.unique ⟨hKdom, hKcard⟩
    exact huD (hKD ▸ Finset.mem_insert_self u (D.erase v))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hzero | hone
  · have hempty : G.extPrivateNeighborFinset v D = ∅ := Finset.card_eq_zero.mp hzero
    obtain ⟨u, hvu⟩ := hnoiso v
    by_cases huD : u ∈ D
    · have hdom_erase : G.IsDominatingSet ((D.erase v : Finset V) : Set V) := by
        refine isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ ?_
        simp only [Finset.mem_coe, Finset.mem_erase, not_and] at hx
        by_cases hxv : x = v
        · exact ⟨u, by simp [(G.ne_of_adj hvu).symm, huD], hxv ▸ hvu⟩
        · have hxD : x ∉ D := fun h ↦ hx hxv h
          obtain ⟨w, hwD, hxw⟩ :=
            (isDominatingSet_iff.mp hD.isMinDominatingSet.isDominatingSet x).resolve_left hxD
          by_cases hwv : w = v
          · have hnotepn : x ∉ G.extPrivateNeighborFinset v D := by simp [hempty]
            rw [mem_extPrivateNeighborFinset] at hnotepn
            push Not at hnotepn
            obtain ⟨z, hzD, hzv, hzx⟩ := hnotepn hxD (hwv ▸ hxw).symm
            exact ⟨z, by simp [hzv, hzD], hzx.symm⟩
          · exact ⟨w, by simp [hwv, hwD], hxw⟩
      have hle := G.dominationNumber_le_of_isDominatingSet hdom_erase
      rw [Finset.card_erase_of_mem hv, ← hD.isMinDominatingSet.card_eq] at hle
      have hpos : 0 < D.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    · exact hcontra_swap u huD hvu.symm fun w hw ↦ by simp [hempty] at hw
  · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hone
    have hu_mem : u ∈ G.extPrivateNeighborFinset v D := by rw [hu_eq]; simp
    have hu_spec := (G.mem_extPrivateNeighborFinset v D u).mp hu_mem
    exact hcontra_swap u hu_spec.1 hu_spec.2.1.symm fun w hw ↦ by
      rw [hu_eq, Finset.mem_singleton] at hw; exact hw

/-- **Fischermann–Rautenbach–Volkmann order bound** (2003): any finite graph without isolated
vertices that has a unique minimum dominating set satisfies $3\gamma(G) \le |V(G)|$. -/
theorem three_mul_dominationNumber_le_card_of_hasUniqueMinDominatingSet [Fintype V]
    {G : SimpleGraph V}
    (hnoiso : ∀ v : V, ∃ u : V, G.Adj v u)
    (hU : G.HasUniqueMinDominatingSet) :
    3 * G.dominationNumber ≤ Fintype.card V := by
  classical
  obtain ⟨D, hD⟩ := (G.hasUniqueMinDominatingSet_iff_exists_isUniqueMinDominatingSet).mp hU
  have hdisj_epn : (D : Set V).PairwiseDisjoint (fun v ↦ G.extPrivateNeighborFinset v D) :=
    fun v₁ hv₁ v₂ _ hne ↦ G.extPrivateNeighborFinset_disjoint_of_ne D hv₁ hne
  have hdisj_D : Disjoint (D.biUnion fun v ↦ G.extPrivateNeighborFinset v D) D :=
    (Finset.disjoint_biUnion_left D (fun v ↦ G.extPrivateNeighborFinset v D) D).mpr fun v _ ↦
      G.extPrivateNeighborFinset_disjoint_self v D
  have h2D : 2 * D.card ≤ (D.biUnion fun v ↦ G.extPrivateNeighborFinset v D).card := by
    rw [Finset.card_biUnion hdisj_epn]
    calc 2 * D.card = ∑ _v ∈ D, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ D, (G.extPrivateNeighborFinset v D).card := Finset.sum_le_sum fun v hv ↦
          two_le_card_extPrivateNeighborFinset_of_isUniqueMinDominatingSet hnoiso hD hv
  have hunion : ((D.biUnion fun v ↦ G.extPrivateNeighborFinset v D) ∪ D).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj_D] at hunion
  rw [← hD.isMinDominatingSet.card_eq]
  omega

end PrivateNeighborBound

/-! ### 5. Perfect (Efficient) Domination -/

section PerfectDomination

variable {V W : Type*}

/-- A finset `D` is a **perfect dominating set** (also called an *efficient* dominating set) of `G`
if `D` is an independent dominating set such that every vertex outside `D` has a unique neighbor
in `D`. -/
def IsPerfectDominatingSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  G.IsDominatingSet (D : Set V) ∧ G.IsIndepSet (D : Set V) ∧
    ∀ y, y ∉ D → ∃! x, x ∈ D ∧ G.Adj x y

lemma isPerfectDominatingSet_def (G : SimpleGraph V) (D : Finset V) :
    G.IsPerfectDominatingSet D ↔
      G.IsDominatingSet (D : Set V) ∧ G.IsIndepSet (D : Set V) ∧
        ∀ y, y ∉ D → ∃! x, x ∈ D ∧ G.Adj x y := Iff.rfl

@[grind =]
lemma isPerfectDominatingSet_iff (G : SimpleGraph V) (D : Finset V) :
    G.IsPerfectDominatingSet D ↔
      G.IsDominatingSet (D : Set V) ∧ G.IsIndepSet (D : Set V) ∧
        ∀ y, y ∉ D → ∃! x, x ∈ D ∧ G.Adj x y := Iff.rfl

/-- A finset `D` is a perfect dominating set iff `D` dominates `G` and the closed neighborhoods
`N_G[d]` ($d \in D$) are pairwise disjoint (so they partition `V`). -/
theorem isPerfectDominatingSet_iff_pairwiseDisjoint_closedNeighborSet
    (G : SimpleGraph V) (D : Finset V) :
    G.IsPerfectDominatingSet D ↔
      G.IsDominatingSet (D : Set V) ∧ (D : Set V).PairwiseDisjoint G.closedNeighborSet := by
  rw [isPerfectDominatingSet_iff]
  refine ⟨fun ⟨hdom, hindep, huniq⟩ ↦ ⟨hdom, fun x₁ hx₁ x₂ hx₂ hne ↦ ?_⟩,
    fun ⟨hdom, hdisj⟩ ↦ ⟨hdom, ?_, ?_⟩⟩
  · rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    simp only [mem_closedNeighborSet] at hy₁ hy₂
    rcases hy₁ with rfl | h₁ <;> rcases hy₂ with rfl | h₂
    · exact hne rfl
    · exact hindep hx₂ hx₁ (Ne.symm hne) h₂
    · exact hindep hx₁ hx₂ hne h₁
    · by_cases hyD : y ∈ D
      · exact hindep hx₁ hyD (G.ne_of_adj h₁) h₁
      · obtain ⟨x, _, hxuniq⟩ := huniq y hyD
        exact hne ((hxuniq x₁ ⟨hx₁, h₁⟩).trans (hxuniq x₂ ⟨hx₂, h₂⟩).symm)
  · intro x₁ hx₁ x₂ hx₂ hne hadj
    exact Set.disjoint_left.mp (hdisj hx₁ hx₂ hne) (Or.inr hadj) (G.self_mem_closedNeighborSet x₂)
  · intro y hyD
    obtain ⟨x, hxD, hyx⟩ := (isDominatingSet_iff.mp hdom y).resolve_left hyD
    refine ⟨x, ⟨hxD, hyx.symm⟩, fun x' ⟨hx'D, hx'y⟩ ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hx'D hxD hne) (Or.inr hx'y) (Or.inr hyx.symm)

/-- Every perfect dominating set is a minimum dominating set. -/
theorem IsPerfectDominatingSet.isMinDominatingSet [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsPerfectDominatingSet D) : G.IsMinDominatingSet D := by
  obtain ⟨hdom, hdisj⟩ :=
    (G.isPerfectDominatingSet_iff_pairwiseDisjoint_closedNeighborSet D).mp hD
  exact ⟨hdom, (le_antisymm (G.dominationNumber_le_of_isDominatingSet hdom)
    (card_le_dominationNumber_of_pairwiseDisjoint_closedNeighborSet hdisj)).symm⟩

private lemma pairwiseDisjoint_of_card_biUnion_eq {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (h : (s.biUnion f).card = ∑ x ∈ s, (f x).card) :
    (s : Set α).PairwiseDisjoint f := by
  classical
  intro a ha b hb hab
  rw [Function.onFun, Finset.disjoint_left]
  intro y hya hyb
  have h_er_lt : (({a, b} : Finset α).biUnion f).card < (f a).card + (f b).card := by
    rw [Finset.biUnion_insert, Finset.singleton_biUnion]
    have hpos : 0 < (f a ∩ f b).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hya, hyb⟩⟩
    have hcu := Finset.card_union_add_card_inter (f a) (f b)
    omega
  let rest : Finset α := (s.erase a).erase b
  have hdisj_ab : Disjoint ({a, b} : Finset α) rest := by
    rw [Finset.disjoint_left]
    intro x hx hxr
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxr).2).1 rfl
    · exact (Finset.mem_erase.mp hxr).1 (Finset.mem_singleton.mp hxb)
  have hunion_s : ({a, b} : Finset α) ∪ rest = s := by
    ext x
    simp only [rest, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    have ha' : a ∈ s := ha
    have hb' : b ∈ s := hb
    grind
  have hbi_eq : s.biUnion f = ({a, b} : Finset α).biUnion f ∪ rest.biUnion f := by
    rw [← hunion_s, Finset.union_biUnion]
  have hsum_eq : ∑ x ∈ s, (f x).card = (f a).card + (f b).card + ∑ x ∈ rest, (f x).card := by
    rw [← hunion_s, Finset.sum_union hdisj_ab, Finset.sum_pair hab]
  have hle1 : (s.biUnion f).card ≤ (({a, b} : Finset α).biUnion f).card + (rest.biUnion f).card :=
    hbi_eq ▸ Finset.card_union_le _ _
  have hle2 : (rest.biUnion f).card ≤ ∑ x ∈ rest, (f x).card := Finset.card_biUnion_le
  omega

/-- Degree-sum characterization of perfect domination: a dominating set `D` is perfect iff
$\sum_{x \in D} \deg_G(x) = |V| - |D|$. -/
theorem isPerfectDominatingSet_iff_sum_degree_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    G.IsPerfectDominatingSet D ↔
      G.IsDominatingSet (D : Set V) ∧ ∑ x ∈ D, G.degree x = Fintype.card V - D.card := by
  classical
  rw [isPerfectDominatingSet_iff_pairwiseDisjoint_closedNeighborSet]
  refine and_congr_right fun hdom ↦ ?_
  have hbiUnion : D.biUnion G.closedNeighborFinset = Finset.univ := by
    rw [← finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    exact (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ D).mp hdom
  have hcard_closed : ∀ x : V, (G.closedNeighborFinset x).card = G.degree x + 1 := fun x ↦ by
    rw [closedNeighborFinset_def, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
      card_neighborFinset_eq_degree]
  have hsum_closed : ∑ x ∈ D, (G.closedNeighborFinset x).card = (∑ x ∈ D, G.degree x) + D.card := by
    simp [hcard_closed, Finset.sum_add_distrib]
  have hdisj_iff : (D : Set V).PairwiseDisjoint G.closedNeighborSet ↔
      (D : Set V).PairwiseDisjoint G.closedNeighborFinset := by
    refine forall₅_congr fun x₁ _ x₂ _ _ ↦ ?_
    rw [Function.onFun, Function.onFun, ← Finset.disjoint_coe, coe_closedNeighborFinset,
      coe_closedNeighborFinset]
  rw [hdisj_iff]
  have hcard_le_univ : D.card ≤ Fintype.card V := D.card_le_univ
  refine ⟨fun hdisj ↦ ?_, fun hsum ↦ ?_⟩
  · have hcard_eq : (D.biUnion G.closedNeighborFinset).card =
        ∑ x ∈ D, (G.closedNeighborFinset x).card := Finset.card_biUnion hdisj
    rw [hbiUnion, Finset.card_univ, hsum_closed] at hcard_eq
    omega
  · have hcard_eq : (D.biUnion G.closedNeighborFinset).card =
        ∑ x ∈ D, (G.closedNeighborFinset x).card := by
      rw [hbiUnion, Finset.card_univ, hsum_closed]
      omega
    exact pairwiseDisjoint_of_card_biUnion_eq D G.closedNeighborFinset hcard_eq

/-- Degree-sum characterization using minimum dominating sets: `D` is a perfect dominating set iff
`D` is a minimum dominating set with $\sum_{x \in D} \deg_G(x) = |V| - \gamma(G)$. -/
theorem isPerfectDominatingSet_iff_isMinDominatingSet_and_sum_degree_eq [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    G.IsPerfectDominatingSet D ↔
      G.IsMinDominatingSet D ∧ ∑ x ∈ D, G.degree x = Fintype.card V - G.dominationNumber := by
  refine ⟨fun h ↦ ?_, fun ⟨hmin, hsum⟩ ↦ ?_⟩
  · have hmin := h.isMinDominatingSet
    have hdeg := ((G.isPerfectDominatingSet_iff_sum_degree_eq D).mp h).2
    exact ⟨hmin, hmin.card_eq ▸ hdeg⟩
  · exact (G.isPerfectDominatingSet_iff_sum_degree_eq D).mpr
      ⟨hmin.isDominatingSet, hmin.card_eq.symm ▸ hsum⟩

lemma Iso.isPerfectDominatingSet_map_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (D : Finset V) :
    H.IsPerfectDominatingSet (D.map e.toEquiv.toEmbedding) ↔ G.IsPerfectDominatingSet D := by
  have himg : ((D.map e.toEquiv.toEmbedding : Finset W) : Set W) = e '' (D : Set V) := by
    simp [Finset.coe_map]
  rw [isPerfectDominatingSet_iff_pairwiseDisjoint_closedNeighborSet,
    isPerfectDominatingSet_iff_pairwiseDisjoint_closedNeighborSet, himg,
    e.isDominatingSet_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x₁ hx₁ x₂ hx₂ hne ↦ ?_, fun h y₁ hy₁ y₂ hy₂ hne ↦ ?_⟩
  · have hd := h ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ (e.injective.ne hne)
    rw [Function.onFun, ← e.image_closedNeighborSet x₁, ← e.image_closedNeighborSet x₂,
      Set.disjoint_image_iff e.injective] at hd
    exact hd
  · rcases hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    have hd := h hx₁ hx₂ fun hEq ↦ hne (congrArg e hEq)
    rw [Function.onFun, ← e.image_closedNeighborSet x₁, ← e.image_closedNeighborSet x₂,
      Set.disjoint_image_iff e.injective]
    exact hd

/-- A graph `G` is **perfectly dominated** if it admits a finite perfect dominating set. -/
def IsPerfectlyDominated (G : SimpleGraph V) : Prop :=
  ∃ D : Finset V, G.IsPerfectDominatingSet D

lemma isPerfectlyDominated_def (G : SimpleGraph V) :
    G.IsPerfectlyDominated ↔ ∃ D : Finset V, G.IsPerfectDominatingSet D := Iff.rfl

@[grind =]
lemma isPerfectlyDominated_iff (G : SimpleGraph V) :
    G.IsPerfectlyDominated ↔ ∃ D : Finset V, G.IsPerfectDominatingSet D := Iff.rfl

lemma Iso.isPerfectlyDominated_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.IsPerfectlyDominated ↔ H.IsPerfectlyDominated := by
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨D.map e.toEquiv.toEmbedding, (e.isPerfectDominatingSet_map_iff D).mpr hD⟩,
    fun ⟨E, hE⟩ ↦ ⟨E.map e.symm.toEquiv.toEmbedding,
      (e.symm.isPerfectDominatingSet_map_iff E).mpr hE⟩⟩

/-- Every finite graph with domination number `1` is perfectly dominated. -/
theorem isPerfectlyDominated_of_dominationNumber_eq_one [Fintype V] {G : SimpleGraph V}
    (h : G.dominationNumber = 1) : G.IsPerfectlyDominated := by
  obtain ⟨D, hdom, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [h] at hcard
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  refine ⟨{v}, (G.isPerfectDominatingSet_iff_pairwiseDisjoint_closedNeighborSet {v}).mpr ⟨hdom, ?_⟩⟩
  simp

end PerfectDomination

/-! ### 6. Fischermann's Bound and Conjecture -/

section Fischermann

/-- **Fischermann's bound** $\mathbf{m}(n, g) = \binom{n - g}{2} - g(g - 2)$ on the number of edges
of an $n$-vertex uniquely dominatable graph with domination number $g \ge 2$ and $n \ge 3g$
(Fischermann–Rautenbach–Volkmann, *Discrete Math.* 260 (2003), 197–203). -/
def fischermannBound (n g : ℕ) : ℕ := (n - g).choose 2 - g * (g - 2)

lemma fischermannBound_def (n g : ℕ) :
    fischermannBound n g = (n - g).choose 2 - g * (g - 2) := rfl

/-- Twice Fischermann's bound expands without truncation for $g \ge 2$ and $3g \le n$. -/
theorem two_mul_fischermannBound_of_three_mul_le {n g : ℕ} (hg : 2 ≤ g) (hn : 3 * g ≤ n) :
    2 * fischermannBound n g = (n - g) * (n - g - 1) - 2 * g * (g - 2) := by
  have heven : 2 ∣ (n - g) * (n - g - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self (n - g))
  have hmul : 2 * g * (g - 2) ≤ (n - g) * (n - g - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 2 * (n - g).choose 2 = (n - g) * (n - g - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' heven]
  have hge : g * (g - 2) ≤ (n - g).choose 2 := by
    have : 2 * (g * (g - 2)) ≤ 2 * (n - g).choose 2 := by
      rw [← mul_assoc, h2]
      exact hmul
    omega
  rw [fischermannBound_def]
  have h2z : (2 : ℤ) * ((n - g).choose 2 : ℤ) = ((n - g : ℕ) : ℤ) * ((n - g - 1 : ℕ) : ℤ) := by
    exact_mod_cast h2
  zify [hge, hmul]
  linarith

/-- Expanded form of twice Fischermann's bound at $n = 3g + r$ for $g \ge 2$. -/
theorem two_mul_fischermannBound_three_mul_add {g r : ℕ} (hg : 2 ≤ g) :
    2 * fischermannBound (3 * g + r) g = 2 * g ^ 2 + 4 * r * g + 2 * g + r ^ 2 - r := by
  rw [two_mul_fischermannBound_of_three_mul_le hg (by omega)]
  have hsub : 3 * g + r - g = 2 * g + r := by omega
  rw [hsub]
  have h1 : 1 ≤ 2 * g + r := by omega
  have h2 : 2 * g * (g - 2) ≤ (2 * g + r) * (2 * g + r - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : r ≤ 2 * g ^ 2 + 4 * r * g + 2 * g + r ^ 2 := by nlinarith
  zify [h1, hg, h2, h3]
  ring

/-- **Fischermann's Conjecture** (Fischermann–Rautenbach–Volkmann, *Discrete Math.* 260 (2003),
197–203): every finite simple graph on $n \ge 3g$ vertices without isolated vertices, with
domination number $g \ge 2$ and a unique minimum dominating set, has at most
$\binom{n - g}{2} - g(g - 2)$ edges. -/
def FischermannConjecture : Prop :=
  ∀ (n g : ℕ), 2 ≤ g → 3 * g ≤ n → ∀ (G : SimpleGraph (Fin n)),
    (∀ v, ∃ u, G.Adj v u) → G.dominationNumber = g → G.HasUniqueMinDominatingSet →
      G.edgeSet.ncard ≤ fischermannBound n g

lemma fischermannConjecture_def :
    FischermannConjecture ↔
      ∀ (n g : ℕ), 2 ≤ g → 3 * g ≤ n → ∀ (G : SimpleGraph (Fin n)),
        (∀ v, ∃ u, G.Adj v u) → G.dominationNumber = g → G.HasUniqueMinDominatingSet →
          G.edgeSet.ncard ≤ fischermannBound n g := Iff.rfl

end Fischermann

/-! ### 7. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- The 3-vertex path graph $P_3$ on `Fin 3` with edges `0 ~ 1` and `1 ~ 2`. -/
def uniqueDomPathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm.symm _ _ h := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  loopless.irrefl u h := by fin_cases u <;> simp at h

@[simp]
lemma uniqueDomPathThreeGraph_adj (u v : Fin 3) :
    uniqueDomPathThreeGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := Iff.rfl

private lemma uniqueDomPathThreeGraph_dominationNumber :
    uniqueDomPathThreeGraph.dominationNumber = 1 := by
  refine le_antisymm ?_ uniqueDomPathThreeGraph.one_le_dominationNumber_of_nonempty
  refine uniqueDomPathThreeGraph.dominationNumber_le_of_isDominatingSet (S := {1})
    (isDominatingSet_iff.mpr fun u ↦ ?_)
  fin_cases u
  · exact Or.inr ⟨1, by simp, by simp⟩
  · exact Or.inl (by simp)
  · exact Or.inr ⟨1, by simp, by simp⟩

/-- Positive witness: `{1}` is a perfect dominating set of $P_3$. -/
theorem uniqueDomPathThreeGraph_isPerfectDominatingSet_one :
    uniqueDomPathThreeGraph.IsPerfectDominatingSet {1} := by
  rw [isPerfectDominatingSet_iff_pairwiseDisjoint_closedNeighborSet]
  refine ⟨isDominatingSet_iff.mpr fun u ↦ ?_, by simp⟩
  fin_cases u
  · exact Or.inr ⟨1, by simp, by simp⟩
  · exact Or.inl (by simp)
  · exact Or.inr ⟨1, by simp, by simp⟩

/-- Positive witness: the unique minimum dominating set of $P_3$ is `{1}`, so $P_3$ is uniquely
dominatable. -/
theorem uniqueDomPathThreeGraph_hasUniqueMinDominatingSet :
    uniqueDomPathThreeGraph.HasUniqueMinDominatingSet := by
  rw [hasUniqueMinDominatingSet_iff_exists_isUniqueMinDominatingSet]
  refine ⟨{1}, uniqueDomPathThreeGraph_isPerfectDominatingSet_one.isMinDominatingSet, fun K hK ↦ ?_⟩
  have hcard : K.card = 1 := hK.card_eq.trans uniqueDomPathThreeGraph_dominationNumber
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  fin_cases v
  · exfalso
    obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hK.isDominatingSet 2).resolve_left (by simp)
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
    subst hw
    simp at hadj
  · rfl
  · exfalso
    obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hK.isDominatingSet 0).resolve_left (by simp)
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
    subst hw
    simp at hadj

/-- Positive witness: the center vertex `1` of $P_3$ has exactly `2` exterior private neighbors
relative to `{1}`. -/
theorem uniqueDomPathThreeGraph_card_extPrivateNeighborFinset_one :
    (uniqueDomPathThreeGraph.extPrivateNeighborFinset 1 {1}).card = 2 := by
  have heq : uniqueDomPathThreeGraph.extPrivateNeighborFinset 1 {1} = {0, 2} := by
    ext u
    simp only [mem_extPrivateNeighborFinset, Finset.mem_singleton, Finset.mem_insert]
    fin_cases u <;> simp
  rw [heq, Finset.card_pair (by decide)]

/-- Negative witness: $K_2$ does not have a unique minimum dominating set, because both `{0}` and
`{1}` are minimum dominating sets of size `1`. -/
theorem not_hasUniqueMinDominatingSet_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).HasUniqueMinDominatingSet := by
  rw [hasUniqueMinDominatingSet_iff_exists_isUniqueMinDominatingSet]
  rintro ⟨D, hD⟩
  have h0 : (⊤ : SimpleGraph (Fin 2)).IsMinDominatingSet {0} := by
    refine ⟨isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ⟨0, by simp, ?_⟩,
      by simp [dominationNumber_top_fin_two]⟩
    simpa [top_adj] using (show u ≠ 0 from by simpa using hu)
  have h1 : (⊤ : SimpleGraph (Fin 2)).IsMinDominatingSet {1} := by
    refine ⟨isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ⟨1, by simp, ?_⟩,
      by simp [dominationNumber_top_fin_two]⟩
    simpa [top_adj] using (show u ≠ 1 from by simpa using hu)
  have h01 : ({0} : Finset (Fin 2)) = {1} := (hD.unique h0).trans (hD.unique h1).symm
  have : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := h01 ▸ Finset.mem_singleton_self 0
  simp at this

end Witnesses

end SimpleGraph
