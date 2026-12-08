module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Distance Domination, Independent Distance Domination, and Isolating Sets

Reusable Layer-3 combinatorics for distance-$k$ domination, independent distance-$k$ domination,
pigeonhole bounds on partitions into independent distance-dominating sets, and isolating
(vertex-edge dominating) sets on canonical Mathlib `SimpleGraph` carriers (finite or infinite).

## Main declarations

- **Distance-$k$ domination**: `SimpleGraph.IsDistDominatingSet`,
  `SimpleGraph.isDistDominatingSet_def`, `SimpleGraph.isDistDominatingSet_iff`,
  `SimpleGraph.isDistDominatingSet_univ`, `SimpleGraph.isDistDominatingSet_empty_iff`,
  `SimpleGraph.isDistDominatingSet_zero_iff`, `SimpleGraph.isDistDominatingSet_one_iff`,
  `SimpleGraph.isDistDominatingSet_iff_biUnion_metricBall_eq_univ`,
  `SimpleGraph.isDistDominatingSet_iff_forall_edistToSet_le`,
  `SimpleGraph.IsDistDominatingSet.mono`, `SimpleGraph.IsDistDominatingSet.mono_dist`,
  `SimpleGraph.IsDistDominatingSet.of_le`, `SimpleGraph.Iso.isDistDominatingSet_image_iff`,
  `SimpleGraph.IsDistDominatingSet.of_ediam_le`.
- **Distance-$k$ domination number**: `SimpleGraph.distDomNum`, `SimpleGraph.distDomNum_def`,
  `SimpleGraph.distDomNum_one`, `SimpleGraph.distDomNum_zero`,
  `SimpleGraph.exists_isDistDominatingSet_card_eq_distDomNum`,
  `SimpleGraph.distDomNum_le_of_isDistDominatingSet`, `SimpleGraph.distDomNum_le_card`,
  `SimpleGraph.one_le_distDomNum_of_nonempty`, `SimpleGraph.distDomNum_of_isEmpty`,
  `SimpleGraph.distDomNum_eq_zero_iff`, `SimpleGraph.distDomNum_anti`,
  `SimpleGraph.distDomNum_anti_graph`, `SimpleGraph.Iso.distDomNum_eq`,
  `SimpleGraph.distDomNum_eq_one_of_ediam_le`.
- **Independent distance-$k$ domination**: `SimpleGraph.IsIndepDistDominatingSet`,
  `SimpleGraph.isIndepDistDominatingSet_def`, `SimpleGraph.isIndepDistDominatingSet_iff`,
  `SimpleGraph.isIndepDistDominatingSet_one_iff`,
  `SimpleGraph.Iso.isIndepDistDominatingSet_image_iff`, `SimpleGraph.indepDistDomNumENat`,
  `SimpleGraph.indepDistDomNum`, `Maximal.isDominatingSet`,
  `SimpleGraph.IsIndepSet.exists_maximal_of_finite`,
  `SimpleGraph.exists_isIndepDistDominatingSet_of_pos`,
  `SimpleGraph.indepDistDomNumENat_ne_top_of_pos`,
  `SimpleGraph.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum`,
  `SimpleGraph.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos`,
  `SimpleGraph.distDomNum_le_indepDistDomNum`, `SimpleGraph.distDomNum_le_indepDistDomNum_of_pos`,
  `SimpleGraph.indepDistDomNumENat_zero_eq_top_of_adj`.
- **Partition pigeonhole bounds**:
  `SimpleGraph.exists_isIndepDistDominatingSet_card_mul_le_of_pairwise_disjoint`,
  `SimpleGraph.exists_isIndepDistDominatingSet_card_mul_le_of_partition`,
  `SimpleGraph.exists_colorClass_card_mul_le_of_partition`,
  `SimpleGraph.exists_isIndepDistDominatingSet_card_mul_le_of_nonempty_colorClass`,
  `SimpleGraph.mul_indepDistDomNum_le_card_of_partition`,
  `SimpleGraph.card_image_mul_indepDistDomNum_le_card`.
- **Isolating sets**: `SimpleGraph.IsIsolatingSet`,
  `SimpleGraph.isIsolatingSet_iff_forall_mem_edgeSet`,
  `SimpleGraph.isIsolatingSet_iff_isIndepSet_compl`,
  `SimpleGraph.IsIsolatingSet.isDistDominatingSet_two`,
  `SimpleGraph.isIsolatingSet_iff_isDistDominatingSet_two_and_isIndepSet_compl`,
  `SimpleGraph.IsIndepIsolatingSet`,
  `SimpleGraph.isIndepIsolatingSet_iff_isIndepDistDominatingSet_two_and_isIndepSet_compl`,
  `SimpleGraph.exists_isIndepIsolatingSet_of_finite`.
- **Witnesses**: concrete witnesses on `pathGraph 4`, `⊤ : SimpleGraph (Fin 2)`, `cycleGraph 5`,
  and `⊥ : SimpleGraph (Fin 2)`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Distance-`k` Dominating Sets -/

section DistDominatingSet

variable {V W : Type*}

/-- A vertex subset `S : Set V` is **distance-`k` dominating** (or **`k`-dominating**) in `G`
if every vertex `v : V` lies within extended graph distance at most `k` of some vertex `u ∈ S`. -/
def IsDistDominatingSet (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.edist v u ≤ k

/-- Definitional expansion of `SimpleGraph.IsDistDominatingSet`. -/
lemma isDistDominatingSet_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsDistDominatingSet k S = ∀ v : V, ∃ u ∈ S, G.edist v u ≤ k := rfl

/-- Logical characterization of `SimpleGraph.IsDistDominatingSet`. -/
@[grind =]
lemma isDistDominatingSet_iff {G : SimpleGraph V} {k : ℕ} {S : Set V} :
    G.IsDistDominatingSet k S ↔ ∀ v : V, ∃ u ∈ S, G.edist v u ≤ k := Iff.rfl

/-- `Set.univ` is `k`-dominating in every simple graph. -/
@[simp]
lemma isDistDominatingSet_univ (G : SimpleGraph V) (k : ℕ) : G.IsDistDominatingSet k Set.univ :=
  fun v ↦ ⟨v, Set.mem_univ v, by simp⟩

/-- The empty set is `k`-dominating in `G` if and only if the vertex type `V` is empty. -/
@[simp]
lemma isDistDominatingSet_empty_iff (G : SimpleGraph V) (k : ℕ) :
    G.IsDistDominatingSet k ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ ⟨fun v ↦ let ⟨_, hu, _⟩ := h v; hu⟩, fun _ v ↦ isEmptyElim v⟩

/-- A subset `S` is `0`-dominating in `G` if and only if `S = Set.univ`. -/
@[simp]
lemma isDistDominatingSet_zero_iff (G : SimpleGraph V) (S : Set V) :
    G.IsDistDominatingSet 0 S ↔ S = Set.univ := by
  simp only [isDistDominatingSet_iff, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff,
    Set.eq_univ_iff_forall]
  exact ⟨fun h v ↦ let ⟨u, hu, hvu⟩ := h v; hvu ▸ hu, fun h v ↦ ⟨v, h v, rfl⟩⟩

/-- `1`-domination coincides with ordinary domination `SimpleGraph.IsDominatingSet`. -/
@[simp]
lemma isDistDominatingSet_one_iff (G : SimpleGraph V) (S : Set V) :
    G.IsDistDominatingSet 1 S ↔ G.IsDominatingSet S := by
  rw [isDistDominatingSet_iff, isDominatingSet_iff]
  simp only [Nat.cast_one, edist_le_one_iff_adj_or_eq]
  refine ⟨fun h u ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨w, hw, hadj | rfl⟩ := h u
    · exact Or.inr ⟨w, hw, hadj⟩
    · exact Or.inl hw
  · rcases h v with hv | ⟨u, hu, hadj⟩
    · exact ⟨v, hv, Or.inr rfl⟩
    · exact ⟨u, hu, Or.inl hadj⟩

/-- A subset `S` is `k`-dominating iff the closed metric balls of radius `k` centered at `S` cover
`Set.univ`. -/
theorem isDistDominatingSet_iff_biUnion_metricBall_eq_univ (G : SimpleGraph V) (k : ℕ)
    (S : Set V) : G.IsDistDominatingSet k S ↔ (⋃ u ∈ S, G.metricBall u k) = Set.univ := by
  simp only [isDistDominatingSet_iff, Set.eq_univ_iff_forall, Set.mem_iUnion, mem_metricBall_iff,
    exists_prop]
  refine forall_congr' fun v ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [edist_comm]

/-- A subset `S` is `k`-dominating iff every vertex lies at extended distance at most `k` from
`S`. -/
theorem isDistDominatingSet_iff_forall_edistToSet_le (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsDistDominatingSet k S ↔ ∀ v : V, G.edistToSet v S ≤ k := by
  rw [isDistDominatingSet_iff]
  refine forall_congr' fun v ↦ ⟨fun ⟨u, hu, hle⟩ ↦ (edistToSet_le_of_mem hu).trans hle, fun h ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ G.edistToSet v S :=
    le_edistToSet_iff.mpr fun u hu ↦ Order.add_one_le_of_lt (hno u hu)
  have hlt : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self k)
  exact not_lt_of_ge h (lt_of_lt_of_le hlt hle)

/-- Upward monotonicity of `IsDistDominatingSet` in the subset `S`. -/
theorem IsDistDominatingSet.mono {G : SimpleGraph V} {k : ℕ} {S T : Set V}
    (hS : G.IsDistDominatingSet k S) (hST : S ⊆ T) : G.IsDistDominatingSet k T :=
  fun v ↦ let ⟨u, hu, hle⟩ := hS v; ⟨u, hST hu, hle⟩

/-- Upward monotonicity of `IsDistDominatingSet` in the distance threshold `k`. -/
theorem IsDistDominatingSet.mono_dist {G : SimpleGraph V} {k₁ k₂ : ℕ} {S : Set V}
    (hS : G.IsDistDominatingSet k₁ S) (hk : k₁ ≤ k₂) : G.IsDistDominatingSet k₂ S :=
  fun v ↦ let ⟨u, hu, hle⟩ := hS v; ⟨u, hu, hle.trans (Nat.cast_le.mpr hk)⟩

/-- Adding edges preserves `k`-domination. -/
theorem IsDistDominatingSet.of_le {G H : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : G.IsDistDominatingSet k S) (hGH : G ≤ H) : H.IsDistDominatingSet k S :=
  fun v ↦ let ⟨u, hu, hle⟩ := hS v; ⟨u, hu, (edist_anti hGH).trans hle⟩

/-- Graph isomorphisms preserve and reflect `k`-dominating sets. -/
theorem Iso.isDistDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (S : Set V) : H.IsDistDominatingSet k (e '' S) ↔ G.IsDistDominatingSet k S := by
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨_, ⟨u, hu, rfl⟩, hle⟩ := h (e v)
    exact ⟨u, hu, by simpa [e.edist_eq] using hle⟩
  · obtain ⟨u, hu, hle⟩ := h (e.symm w)
    refine ⟨e u, ⟨u, hu, rfl⟩, ?_⟩
    calc H.edist w (e u) = H.edist (e (e.symm w)) (e u) := by simp
      _ = G.edist (e.symm w) u := e.edist_eq _ _
      _ ≤ k := hle

/-- In a graph of extended diameter at most `k`, every nonempty vertex set is `k`-dominating. -/
theorem IsDistDominatingSet.of_ediam_le {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hdiam : G.ediam ≤ k) (hS : S.Nonempty) : G.IsDistDominatingSet k S :=
  fun _ ↦ let ⟨u, hu⟩ := hS; ⟨u, hu, edist_le_ediam.trans hdiam⟩

end DistDominatingSet

/-! ### 2. Distance-`k` Domination Number -/

section DistDomNum

variable {V W : Type*}

/-- The **distance-`k` domination number** $\gamma_k(G)$ of a finite simple graph `G`: the minimum
cardinality of a `k`-dominating set in `G`. -/
noncomputable def distDomNum [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {n | n ≤ Fintype.card V ∧ ∃ S : Finset V, G.IsDistDominatingSet k (S : Set V) ∧ S.card = n}

/-- Definitional simplification of `SimpleGraph.distDomNum` removing the redundant `≤ card V`
bound. -/
theorem distDomNum_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.distDomNum k =
      sInf {n | ∃ S : Finset V, G.IsDistDominatingSet k (S : Set V) ∧ S.card = n} := by
  rw [distDomNum]
  congr 1
  ext n
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- For `k = 1`, `G.distDomNum 1` equals the ordinary domination number `G.dominationNumber`. -/
@[simp]
theorem distDomNum_one [Fintype V] (G : SimpleGraph V) : G.distDomNum 1 = G.dominationNumber := by
  rw [distDomNum_def, dominationNumber_def]
  simp only [isDistDominatingSet_one_iff]

/-- For `k = 0`, `G.distDomNum 0` equals `Fintype.card V`. -/
@[simp]
theorem distDomNum_zero [Fintype V] (G : SimpleGraph V) : G.distDomNum 0 = Fintype.card V := by
  rw [distDomNum_def]
  have heq : {n | ∃ S : Finset V, G.IsDistDominatingSet 0 (S : Set V) ∧ S.card = n} =
      {Fintype.card V} := by
    ext n
    simp only [isDistDominatingSet_zero_iff, Finset.coe_eq_univ, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨S, hS, hc⟩ ↦ by subst hS; simpa using hc.symm,
      fun hn ↦ ⟨Finset.univ, rfl, by simp [hn]⟩⟩
  rw [heq, csInf_singleton]

/-- Every finite simple graph admits a `k`-dominating finset realizing `G.distDomNum k`. -/
theorem exists_isDistDominatingSet_card_eq_distDomNum [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ∃ S : Finset V, G.IsDistDominatingSet k (S : Set V) ∧ S.card = G.distDomNum k := by
  rw [distDomNum_def]
  exact Nat.sInf_mem (s := {n | ∃ S : Finset V, G.IsDistDominatingSet k (S : Set V) ∧ S.card = n})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

/-- Every `k`-dominating finset has cardinality at least `G.distDomNum k`. -/
theorem distDomNum_le_of_isDistDominatingSet [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset V} (hS : G.IsDistDominatingSet k (S : Set V)) : G.distDomNum k ≤ S.card := by
  rw [distDomNum_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- `G.distDomNum k` is bounded above by `Fintype.card V`. -/
theorem distDomNum_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.distDomNum k ≤ Fintype.card V :=
  (G.distDomNum_le_of_isDistDominatingSet (S := Finset.univ)
    (by simp)).trans_eq Finset.card_univ

/-- On any nonempty finite graph, `1 ≤ G.distDomNum k`. -/
theorem one_le_distDomNum_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    1 ≤ G.distDomNum k := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDistDominatingSet_card_eq_distDomNum k
  rw [← hcard]
  exact Nat.pos_of_ne_zero fun hc ↦ by
    have h0 := Finset.card_eq_zero.mp hc
    subst h0
    simp only [Finset.coe_empty, isDistDominatingSet_empty_iff] at hS
    exact not_isEmpty_of_nonempty V hS

/-- On an empty vertex type, `G.distDomNum k = 0`. -/
@[simp]
theorem distDomNum_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.distDomNum k = 0 :=
  Nat.eq_zero_of_le_zero (G.distDomNum_le_card k |>.trans_eq Fintype.card_eq_zero)

/-- `G.distDomNum k = 0` if and only if the vertex type `V` is empty. -/
@[grind =]
theorem distDomNum_eq_zero_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.distDomNum k = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by have := G.one_le_distDomNum_of_nonempty k; omega,
    fun _ ↦ G.distDomNum_of_isEmpty k⟩

/-- `G.distDomNum` is antitone in the distance radius `k`. -/
theorem distDomNum_anti [Fintype V] (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.distDomNum k₂ ≤ G.distDomNum k₁ := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDistDominatingSet_card_eq_distDomNum k₁
  exact (G.distDomNum_le_of_isDistDominatingSet (hS.mono_dist hk)).trans_eq hcard

/-- Adding edges to a finite graph cannot increase `distDomNum`. -/
theorem distDomNum_anti_graph [Fintype V] {G H : SimpleGraph V} (k : ℕ) (hGH : G ≤ H) :
    H.distDomNum k ≤ G.distDomNum k := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDistDominatingSet_card_eq_distDomNum k
  exact (H.distDomNum_le_of_isDistDominatingSet (hS.of_le hGH)).trans_eq hcard

/-- Graph isomorphisms preserve `distDomNum`. -/
theorem Iso.distDomNum_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.distDomNum k = H.distDomNum k := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hcard⟩ := H.exists_isDistDominatingSet_card_eq_distDomNum k
    have hpre : G.IsDistDominatingSet k (T.map e.symm.toEquiv.toEmbedding : Set V) := by
      simpa [Finset.coe_map] using (e.symm.isDistDominatingSet_image_iff k (T : Set W)).mpr hT
    exact (G.distDomNum_le_of_isDistDominatingSet hpre).trans_eq (by simp [hcard])
  · obtain ⟨S, hS, hcard⟩ := G.exists_isDistDominatingSet_card_eq_distDomNum k
    have himg : H.IsDistDominatingSet k (S.map e.toEquiv.toEmbedding : Set W) := by
      simpa [Finset.coe_map] using (e.isDistDominatingSet_image_iff k (S : Set V)).mpr hS
    exact (H.distDomNum_le_of_isDistDominatingSet himg).trans_eq (by simp [hcard])

/-- A nonempty finite graph of extended diameter at most `k` has `G.distDomNum k = 1`. -/
theorem distDomNum_eq_one_of_ediam_le [Fintype V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (hdiam : G.ediam ≤ k) : G.distDomNum k = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine le_antisymm ?_ (G.one_le_distDomNum_of_nonempty k)
  have hdom : G.IsDistDominatingSet k (({v} : Finset V) : Set V) :=
    IsDistDominatingSet.of_ediam_le hdiam (by simp)
  exact (G.distDomNum_le_of_isDistDominatingSet hdom).trans_eq (Finset.card_singleton v)

end DistDomNum

/-! ### 3. Independent Distance Domination and Existence -/

section IndepDistDom

variable {V W : Type*}

/-- A vertex subset `S : Set V` is **independent `k`-dominating** in `G` if `S` is both an
independent set and a `k`-dominating set of `G`. -/
def IsIndepDistDominatingSet (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  G.IsIndepSet S ∧ G.IsDistDominatingSet k S

/-- Definitional expansion of `SimpleGraph.IsIndepDistDominatingSet`. -/
lemma isIndepDistDominatingSet_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsIndepDistDominatingSet k S = (G.IsIndepSet S ∧ G.IsDistDominatingSet k S) := rfl

/-- Logical characterization of `SimpleGraph.IsIndepDistDominatingSet`. -/
@[grind =]
lemma isIndepDistDominatingSet_iff {G : SimpleGraph V} {k : ℕ} {S : Set V} :
    G.IsIndepDistDominatingSet k S ↔ G.IsIndepSet S ∧ G.IsDistDominatingSet k S := Iff.rfl

/-- Independent `1`-domination coincides with independent domination. -/
@[simp]
lemma isIndepDistDominatingSet_one_iff (G : SimpleGraph V) (S : Set V) :
    G.IsIndepDistDominatingSet 1 S ↔ G.IsIndepSet S ∧ G.IsDominatingSet S := by
  rw [isIndepDistDominatingSet_iff, isDistDominatingSet_one_iff]

/-- Extract independence from `IsIndepDistDominatingSet`. -/
lemma IsIndepDistDominatingSet.isIndepSet {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : G.IsIndepDistDominatingSet k S) : G.IsIndepSet S := hS.1

/-- Extract `k`-domination from `IsIndepDistDominatingSet`. -/
lemma IsIndepDistDominatingSet.isDistDominatingSet {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : G.IsIndepDistDominatingSet k S) : G.IsDistDominatingSet k S := hS.2

/-- Upward monotonicity of `IsIndepDistDominatingSet` in the distance threshold `k`. -/
lemma IsIndepDistDominatingSet.mono_dist {G : SimpleGraph V} {k₁ k₂ : ℕ} {S : Set V}
    (hS : G.IsIndepDistDominatingSet k₁ S) (hk : k₁ ≤ k₂) : G.IsIndepDistDominatingSet k₂ S :=
  ⟨hS.1, hS.2.mono_dist hk⟩

private lemma iso_isIndepSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsIndepSet (e '' S) ↔ G.IsIndepSet S := by
  refine ⟨fun h u hu v hv hne hadj ↦ h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (e.injective.ne hne)
    (e.map_adj_iff.mpr hadj), fun h a ha b hb hne hadj ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  exact h hu hv (fun heq ↦ hne (congrArg e heq)) (e.map_adj_iff.mp hadj)

/-- Graph isomorphisms preserve and reflect independent `k`-dominating sets. -/
theorem Iso.isIndepDistDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (S : Set V) :
    H.IsIndepDistDominatingSet k (e '' S) ↔ G.IsIndepDistDominatingSet k S :=
  and_congr (iso_isIndepSet_image_iff e S) (e.isDistDominatingSet_image_iff k S)

/-- The extended-natural **independent distance-`k` domination number** $i_k^{\infty}(G) \in
\mathbb{N}_\infty$: the infimum of `S.encard` over all independent `k`-dominating sets `S`
(equal to `⊤` if none exists). -/
noncomputable def indepDistDomNumENat (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  ⨅ (S : Set V) (_ : G.IsIndepDistDominatingSet k S), S.encard

/-- The natural-valued **independent distance-`k` domination number** $i_k(G) \in \mathbb{N}$,
defined as `(G.indepDistDomNumENat k).toNat` (note this defaults to `0` when `indepDistDomNumENat`
is `⊤`, e.g., for `k = 0` in a graph with at least one edge). -/
noncomputable def indepDistDomNum (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (G.indepDistDomNumENat k).toNat

/-- Definitional expansion of `SimpleGraph.indepDistDomNumENat`. -/
lemma indepDistDomNumENat_def (G : SimpleGraph V) (k : ℕ) :
    G.indepDistDomNumENat k = ⨅ (S : Set V) (_ : G.IsIndepDistDominatingSet k S), S.encard := rfl

/-- Definitional expansion of `SimpleGraph.indepDistDomNum`. -/
lemma indepDistDomNum_def (G : SimpleGraph V) (k : ℕ) :
    G.indepDistDomNum k = (G.indepDistDomNumENat k).toNat := rfl

/-- Any independent `k`-dominating set bounds `indepDistDomNumENat` from above. -/
lemma indepDistDomNumENat_le_of_isIndepDistDominatingSet {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : G.IsIndepDistDominatingSet k S) : G.indepDistDomNumENat k ≤ S.encard :=
  iInf₂_le S hS

/-- Lower-bound characterization of `SimpleGraph.indepDistDomNumENat`. -/
lemma le_indepDistDomNumENat_iff {G : SimpleGraph V} {k : ℕ} {n : ℕ∞} :
    n ≤ G.indepDistDomNumENat k ↔ ∀ S : Set V, G.IsIndepDistDominatingSet k S → n ≤ S.encard :=
  le_iInf₂_iff

/-- `G.indepDistDomNumENat` is antitone in the distance threshold `k`. -/
lemma indepDistDomNumENat_anti (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.indepDistDomNumENat k₂ ≤ G.indepDistDomNumENat k₁ :=
  le_indepDistDomNumENat_iff.mpr fun _ hS ↦
    G.indepDistDomNumENat_le_of_isIndepDistDominatingSet (hS.mono_dist hk)

/-- When `G.indepDistDomNumENat k ≠ ⊤`, `(G.indepDistDomNum k : ℕ∞) = G.indepDistDomNumENat k`. -/
lemma coe_indepDistDomNum_of_ne_top {G : SimpleGraph V} {k : ℕ}
    (h : G.indepDistDomNumENat k ≠ ⊤) : (G.indepDistDomNum k : ℕ∞) = G.indepDistDomNumENat k :=
  ENat.natCast_toNat h

/-- Any finite independent `k`-dominating finset bounds `G.indepDistDomNum k` from above. -/
lemma indepDistDomNum_le_of_isIndepDistDominatingSet {G : SimpleGraph V} {k : ℕ}
    {S : Finset V} (hS : G.IsIndepDistDominatingSet k (S : Set V)) :
    G.indepDistDomNum k ≤ S.card := by
  have hle : G.indepDistDomNumENat k ≤ S.card :=
    (G.indepDistDomNumENat_le_of_isIndepDistDominatingSet hS).trans_eq
      (Set.encard_coe_eq_coe_finsetCard S)
  have hne : G.indepDistDomNumENat k ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top S.card) hle
  rwa [← ENat.natCast_le_natCast, coe_indepDistDomNum_of_ne_top hne]

/-- Graph isomorphisms preserve `indepDistDomNumENat`. -/
theorem Iso.indepDistDomNumENat_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.indepDistDomNumENat k = H.indepDistDomNumENat k := by
  refine le_antisymm ?_ ?_
  · refine le_indepDistDomNumENat_iff.mpr fun T hT ↦ ?_
    rw [← e.symm.injective.encard_image T]
    exact G.indepDistDomNumENat_le_of_isIndepDistDominatingSet
      ((e.symm.isIndepDistDominatingSet_image_iff k T).mpr hT)
  · refine le_indepDistDomNumENat_iff.mpr fun S hS ↦ ?_
    rw [← e.injective.encard_image S]
    exact H.indepDistDomNumENat_le_of_isIndepDistDominatingSet
      ((e.isIndepDistDominatingSet_image_iff k S).mpr hS)

/-- Graph isomorphisms preserve `indepDistDomNum`. -/
theorem Iso.indepDistDomNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.indepDistDomNum k = H.indepDistDomNum k := by
  rw [indepDistDomNum_def, indepDistDomNum_def, e.indepDistDomNumENat_eq]

/-- Every inclusion-maximal independent set of any simple graph `G` is a dominating set. -/
theorem _root_.Maximal.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : Maximal G.IsIndepSet S) : G.IsDominatingSet S := by
  rw [isMaximalIndepSet_iff] at hS
  rw [isDominatingSet_iff]
  intro u
  rw [or_iff_not_imp_left]
  intro hu
  by_contra hno
  push Not at hno
  have hins : G.IsIndepSet (insert u S) := by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · exact hno b hb
    · exact fun hadj ↦ hno a ha hadj.symm
    · exact hS.1 ha hb hab
  exact hu (hS.2 (insert u S) hins (Set.subset_insert u S) (Set.mem_insert u S))

/-- In a finite graph, every independent set extends to an inclusion-maximal independent set. -/
theorem IsIndepSet.exists_maximal_of_finite [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) : ∃ T : Set V, S ⊆ T ∧ Maximal G.IsIndepSet T := by
  classical
  cases nonempty_fintype V
  let F : Finset (Finset V) :=
    Finset.univ.filter fun T : Finset V ↦ G.IsIndepSet (T : Set V) ∧ S ⊆ (T : Set V)
  have hSmem : S.toFinset ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, Set.coe_toFinset, true_and]
    exact ⟨hS, Set.Subset.rfl⟩
  obtain ⟨T, hTF, hTmax⟩ := Finset.exists_max_image F Finset.card ⟨S.toFinset, hSmem⟩
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hTF
  refine ⟨(T : Set V), hTF.2, hTF.1, fun U hU hTU ↦ ?_⟩
  have hUF : U.toFinset ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, Set.coe_toFinset, true_and]
    exact ⟨hU, hTF.2.trans hTU⟩
  have hcard_le : U.toFinset.card ≤ T.card := hTmax U.toFinset hUF
  have hsub_fin : T ⊆ U.toFinset := fun x hx ↦ Set.mem_toFinset.mpr (hTU hx)
  have heq : T = U.toFinset := Finset.eq_of_subset_of_card_le hsub_fin hcard_le
  intro x hx
  have hx' : x ∈ U.toFinset := Set.mem_toFinset.mpr hx
  rw [← heq] at hx'
  exact hx'

/-- Every finite simple graph admits a finite independent `k`-dominating set for all `k ≥ 1`. -/
theorem exists_isIndepDistDominatingSet_of_pos [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : ∃ S : Finset V, G.IsIndepDistDominatingSet k (S : Set V) := by
  classical
  obtain ⟨T, -, hTmax⟩ := IsIndepSet.exists_maximal_of_finite (G := G) (Set.pairwise_empty _)
  refine ⟨(Set.toFinite T).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have h1 : G.IsIndepDistDominatingSet 1 T := by
    rw [isIndepDistDominatingSet_one_iff]
    exact ⟨hTmax.prop, hTmax.isDominatingSet⟩
  exact h1.mono_dist hk

/-- For every finite simple graph and `k ≥ 1`, `G.indepDistDomNumENat k ≠ ⊤`. -/
theorem indepDistDomNumENat_ne_top_of_pos [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.indepDistDomNumENat k ≠ ⊤ := by
  obtain ⟨S, hS⟩ := G.exists_isIndepDistDominatingSet_of_pos hk
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top S.card)
    ((G.indepDistDomNumENat_le_of_isIndepDistDominatingSet hS).trans_eq
      (Set.encard_coe_eq_coe_finsetCard S))

/-- For `k ≥ 1` on a finite graph, `(G.indepDistDomNum k : ℕ∞) = G.indepDistDomNumENat k`. -/
theorem coe_indepDistDomNum_of_pos [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (G.indepDistDomNum k : ℕ∞) = G.indepDistDomNumENat k :=
  coe_indepDistDomNum_of_ne_top (G.indepDistDomNumENat_ne_top_of_pos hk)

/-- When `G.indepDistDomNumENat k ≠ ⊤`, `G.indepDistDomNum k` is attained by a finite independent
`k`-dominating finset. -/
theorem exists_isIndepDistDominatingSet_card_eq_indepDistDomNum [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : G.indepDistDomNumENat k ≠ ⊤) :
    ∃ S : Finset V, G.IsIndepDistDominatingSet k (S : Set V) ∧ S.card = G.indepDistDomNum k := by
  classical
  let B : Set ℕ := {n | ∃ S : Finset V, G.IsIndepDistDominatingSet k (S : Set V) ∧ S.card = n}
  have hBne : B.Nonempty := by
    by_contra hBempty
    have hnone : ∀ S : Set V, ¬ G.IsIndepDistDominatingSet k S := fun S hS ↦ by
      let Sfin := (Set.toFinite S).toFinset
      refine hBempty ⟨Sfin.card, Sfin, ?_, rfl⟩
      simpa [Sfin] using hS
    have htop : G.indepDistDomNumENat k = ⊤ :=
      top_le_iff.mp (le_indepDistDomNumENat_iff.mpr fun S hS ↦ absurd hS (hnone S))
    exact hk htop
  obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hBne
  refine ⟨S, hS, ?_⟩
  have hcast : ((sInf B : ℕ) : ℕ∞) = G.indepDistDomNumENat k := by
    refine le_antisymm ?_ ?_
    · refine le_indepDistDomNumENat_iff.mpr fun T hT ↦ ?_
      rw [← (Set.toFinite T).coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
      exact Nat.cast_le.mpr (Nat.sInf_le ⟨(Set.toFinite T).toFinset, by simpa using hT, rfl⟩)
    · rw [← hcard, ← Set.encard_coe_eq_coe_finsetCard S]
      exact G.indepDistDomNumENat_le_of_isIndepDistDominatingSet hS
  have heq : G.indepDistDomNum k = sInf B := by
    rw [indepDistDomNum_def, ← hcast, ENat.toNat_natCast]
  exact hcard.trans heq.symm

/-- For every `k ≥ 1` on a finite graph, `G.indepDistDomNum k` is attained by a finite independent
`k`-dominating finset. -/
theorem exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset V, G.IsIndepDistDominatingSet k (S : Set V) ∧ S.card = G.indepDistDomNum k :=
  exists_isIndepDistDominatingSet_card_eq_indepDistDomNum (G.indepDistDomNumENat_ne_top_of_pos hk)

/-- Whenever `G.indepDistDomNumENat k ≠ ⊤`, $\gamma_k(G) \le i_k(G)$. -/
theorem distDomNum_le_indepDistDomNum [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.indepDistDomNumENat k ≠ ⊤) : G.distDomNum k ≤ G.indepDistDomNum k := by
  obtain ⟨S, hS, hcard⟩ := exists_isIndepDistDominatingSet_card_eq_indepDistDomNum hk
  exact (G.distDomNum_le_of_isDistDominatingSet hS.isDistDominatingSet).trans_eq hcard

/-- For every `k ≥ 1` on a finite graph, $\gamma_k(G) \le i_k(G)$. -/
theorem distDomNum_le_indepDistDomNum_of_pos [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : G.distDomNum k ≤ G.indepDistDomNum k :=
  distDomNum_le_indepDistDomNum (G.indepDistDomNumENat_ne_top_of_pos hk)

/-- In any graph with at least one edge, no independent `0`-dominating set exists, so
`G.indepDistDomNumENat 0 = ⊤`. -/
theorem indepDistDomNumENat_zero_eq_top_of_adj {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    G.indepDistDomNumENat 0 = ⊤ := by
  refine top_le_iff.mp (le_indepDistDomNumENat_iff.mpr fun S hS ↦ ?_)
  exfalso
  have hU : S = Set.univ := (isDistDominatingSet_zero_iff G S).mp hS.isDistDominatingSet
  rw [hU] at hS
  exact hS.isIndepSet (Set.mem_univ u) (Set.mem_univ v) huv.ne huv

end IndepDistDom

/-! ### 4. Partition Pigeonhole Bounds -/

section PartitionPigeonhole

variable {V : Type*}

/-- **Pigeonhole bound for pairwise disjoint families**: if `r ≥ 1` and `P : Fin r → Finset V`
is a pairwise disjoint family of independent `k`-dominating sets of a finite graph `G`, then
some `P i` is independent `k`-dominating and satisfies `r * (P i).card ≤ Fintype.card V`. -/
theorem exists_isIndepDistDominatingSet_card_mul_le_of_pairwise_disjoint [Fintype V]
    {G : SimpleGraph V} {r k : ℕ} (hr : 0 < r) (P : Fin r → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hdom : ∀ i : Fin r, G.IsIndepDistDominatingSet k (P i : Set V)) :
    ∃ i : Fin r, G.IsIndepDistDominatingSet k (P i : Set V) ∧ r * (P i).card ≤ Fintype.card V := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨i, -, himin⟩ := Finset.exists_min_image Finset.univ (fun j : Fin r ↦ (P j).card)
    Finset.univ_nonempty
  have hsum : (∑ j : Fin r, (P j).card) ≤ Fintype.card V := by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ hdisj hab)]
    exact Finset.card_le_univ _
  have hmul : r * (P i).card ≤ ∑ j : Fin r, (P j).card := by
    calc r * (P i).card = ∑ _j : Fin r, (P i).card := by simp
      _ ≤ ∑ j : Fin r, (P j).card := Finset.sum_le_sum fun j _ ↦ himin j (Finset.mem_univ j)
  exact ⟨i, hdom i, hmul.trans hsum⟩

/-- Color-class index form of the partition pigeonhole bound: if `c : V → Fin r` (`r ≥ 1`)
partitions `V` into independent `k`-dominating color classes, some color `i` has
`r * (Finset.univ.filter fun v ↦ c v = i).card ≤ Fintype.card V`. -/
theorem exists_colorClass_card_mul_le_of_partition [Fintype V] {G : SimpleGraph V} {r k : ℕ}
    (hr : 0 < r) (c : V → Fin r) (hc : ∀ i : Fin r, G.IsIndepDistDominatingSet k (c ⁻¹' {i})) :
    ∃ i : Fin r, G.IsIndepDistDominatingSet k (c ⁻¹' {i}) ∧
      r * (Finset.univ.filter fun v : V ↦ c v = i).card ≤ Fintype.card V := by
  classical
  let P : Fin r → Finset V := fun i ↦ Finset.univ.filter fun v : V ↦ c v = i
  have hPcoe : ∀ i : Fin r, (P i : Set V) = c ⁻¹' {i} := fun i ↦ by ext v; simp [P]
  have hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun v hvi hvj ↦
      hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  obtain ⟨i, hi_dom, hi_le⟩ := exists_isIndepDistDominatingSet_card_mul_le_of_pairwise_disjoint
    hr P hdisj fun j ↦ (hPcoe j).symm ▸ hc j
  exact ⟨i, (hPcoe i) ▸ hi_dom, hi_le⟩

/-- **Pigeonhole bound for vertex partitions**: if `c : V → Fin r` (`r ≥ 1`) partitions `V` into
independent `k`-dominating color classes, then there exists an independent `k`-dominating finset
`S` with `r * S.card ≤ Fintype.card V`. -/
theorem exists_isIndepDistDominatingSet_card_mul_le_of_partition [Fintype V]
    {G : SimpleGraph V} {r k : ℕ} (hr : 0 < r) (c : V → Fin r)
    (hc : ∀ i : Fin r, G.IsIndepDistDominatingSet k (c ⁻¹' {i})) :
    ∃ S : Finset V, G.IsIndepDistDominatingSet k (S : Set V) ∧ r * S.card ≤ Fintype.card V := by
  classical
  obtain ⟨i, hi_dom, hi_le⟩ := exists_colorClass_card_mul_le_of_partition hr c hc
  let S : Finset V := Finset.univ.filter fun v : V ↦ c v = i
  have hS : (S : Set V) = c ⁻¹' {i} := by ext v; simp [S]
  exact ⟨S, hS ▸ hi_dom, hi_le⟩

/-- **Pigeonhole bound for nonempty color classes**: on a nonempty finite graph, if every
nonempty color class of `c : V → α` is independent `k`-dominating, then some realized color `a`
satisfies `(Finset.univ.image c).card * (Finset.univ.filter fun v ↦ c v = a).card ≤
Fintype.card V`. -/
theorem exists_isIndepDistDominatingSet_card_mul_le_of_nonempty_colorClass [Fintype V]
    [Nonempty V] {α : Type*} [DecidableEq α] {G : SimpleGraph V} {k : ℕ} (c : V → α)
    (hc : ∀ a : α, (c ⁻¹' {a}).Nonempty → G.IsIndepDistDominatingSet k (c ⁻¹' {a})) :
    ∃ a ∈ Finset.univ.image c, G.IsIndepDistDominatingSet k (c ⁻¹' {a}) ∧
      (Finset.univ.image c).card * (Finset.univ.filter fun v : V ↦ c v = a).card ≤
        Fintype.card V := by
  classical
  let I : Finset α := Finset.univ.image c
  have hIne : I.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  obtain ⟨a, haI, hamin⟩ := Finset.exists_min_image I
    (fun b ↦ (Finset.univ.filter fun v : V ↦ c v = b).card) hIne
  have ha_ne : (c ⁻¹' {a}).Nonempty := by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp haI
    exact ⟨v, rfl⟩
  have hsum : ∑ b ∈ I, (Finset.univ.filter fun v : V ↦ c v = b).card = Fintype.card V := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_image c Finset.univ).symm
  have hmul : I.card * (Finset.univ.filter fun v : V ↦ c v = a).card ≤ Fintype.card V := by
    calc I.card * (Finset.univ.filter fun v : V ↦ c v = a).card
        = ∑ _b ∈ I, (Finset.univ.filter fun v : V ↦ c v = a).card := by simp
      _ ≤ ∑ b ∈ I, (Finset.univ.filter fun v : V ↦ c v = b).card :=
          Finset.sum_le_sum fun b hb ↦ hamin b hb
      _ = Fintype.card V := hsum
  exact ⟨a, haI, hc a ha_ne, hmul⟩

/-- Partitioning `V` into `r` independent `k`-dominating color classes yields
`r * G.indepDistDomNum k ≤ Fintype.card V`. -/
theorem mul_indepDistDomNum_le_card_of_partition [Fintype V] {G : SimpleGraph V} {r k : ℕ}
    (c : V → Fin r) (hc : ∀ i : Fin r, G.IsIndepDistDominatingSet k (c ⁻¹' {i})) :
    r * G.indepDistDomNum k ≤ Fintype.card V := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · obtain ⟨S, hS, hmul⟩ := exists_isIndepDistDominatingSet_card_mul_le_of_partition hr c hc
    exact (Nat.mul_le_mul_left r (indepDistDomNum_le_of_isIndepDistDominatingSet hS)).trans hmul

/-- When every nonempty color class of `c : V → α` on a nonempty finite graph is independent
`k`-dominating, `(Finset.univ.image c).card * G.indepDistDomNum k ≤ Fintype.card V`. -/
theorem card_image_mul_indepDistDomNum_le_card [Fintype V] [Nonempty V] {α : Type*}
    [DecidableEq α] {G : SimpleGraph V} {k : ℕ} (c : V → α)
    (hc : ∀ a : α, (c ⁻¹' {a}).Nonempty → G.IsIndepDistDominatingSet k (c ⁻¹' {a})) :
    (Finset.univ.image c).card * G.indepDistDomNum k ≤ Fintype.card V := by
  classical
  obtain ⟨a, _, ha, hmul⟩ :=
    exists_isIndepDistDominatingSet_card_mul_le_of_nonempty_colorClass c hc
  have hS : G.IsIndepDistDominatingSet k
      ((Finset.univ.filter fun v : V ↦ c v = a : Finset V) : Set V) := by
    convert ha using 1
    ext v; simp
  exact (Nat.mul_le_mul_left _ (indepDistDomNum_le_of_isIndepDistDominatingSet hS)).trans hmul

end PartitionPigeonhole

/-! ### 5. Isolating Sets and Independent Isolating Sets -/

section IsolatingSet

variable {V W : Type*}

/-- A vertex subset `S : Set V` is an **isolating set** (or **vertex-edge dominating set**) of
`G` if every edge `{u, v}` of `G` has at least one endpoint in the closed neighborhood
`G.setClosedNeighborSet S`. Equivalently, `G.IsIndepSet (G.setClosedNeighborSet S)ᶜ`. -/
def IsIsolatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → u ∈ G.setClosedNeighborSet S ∨ v ∈ G.setClosedNeighborSet S

/-- Definitional expansion of `SimpleGraph.IsIsolatingSet`. -/
lemma isIsolatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsIsolatingSet S =
      ∀ ⦃u v : V⦄, G.Adj u v → u ∈ G.setClosedNeighborSet S ∨ v ∈ G.setClosedNeighborSet S := rfl

/-- Logical characterization of `SimpleGraph.IsIsolatingSet`. -/
@[grind =]
lemma isIsolatingSet_iff {G : SimpleGraph V} {S : Set V} :
    G.IsIsolatingSet S ↔
      ∀ ⦃u v : V⦄, G.Adj u v → u ∈ G.setClosedNeighborSet S ∨ v ∈ G.setClosedNeighborSet S :=
  Iff.rfl

/-- Edge-set characterization: `S` is isolating iff every edge `e ∈ G.edgeSet` intersects
`G.setClosedNeighborSet S`. -/
theorem isIsolatingSet_iff_forall_mem_edgeSet (G : SimpleGraph V) (S : Set V) :
    G.IsIsolatingSet S ↔ ∀ e ∈ G.edgeSet, ∃ v ∈ e, v ∈ G.setClosedNeighborSet S := by
  refine ⟨fun h e he ↦ ?_, fun h u v hadj ↦ ?_⟩
  · induction e using Sym2.ind with
    | _ u v =>
      rcases h (G.mem_edgeSet.mp he) with hu | hv
      · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
      · exact ⟨v, Sym2.mem_mk_right u v, hv⟩
  · obtain ⟨w, hwe, hw⟩ := h s(u, v) (G.mem_edgeSet.mpr hadj)
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw

/-- Complement-independence characterization: `S` is isolating in `G` if and only if
`V \ G.setClosedNeighborSet S` is an independent set of `G`. -/
theorem isIsolatingSet_iff_isIndepSet_compl (G : SimpleGraph V) (S : Set V) :
    G.IsIsolatingSet S ↔ G.IsIndepSet (G.setClosedNeighborSet S)ᶜ := by
  rw [isIsolatingSet_iff, isIndepSet_iff]
  refine ⟨fun h u hu v hv _ hadj ↦ ?_, fun h u v hadj ↦ ?_⟩
  · exact (h hadj).elim hu hv
  · by_contra hnot
    rw [not_or] at hnot
    exact h hnot.1 hnot.2 hadj.ne hadj

/-- `Set.univ` is isolating in every simple graph. -/
@[simp]
theorem isIsolatingSet_univ (G : SimpleGraph V) : G.IsIsolatingSet Set.univ :=
  fun _ _ _ ↦ Or.inl (by simp [mem_setClosedNeighborSet])

/-- The empty set is isolating in `G` if and only if `G = ⊥`. -/
@[simp]
theorem isIsolatingSet_empty_iff (G : SimpleGraph V) : G.IsIsolatingSet ∅ ↔ G = ⊥ := by
  simp only [isIsolatingSet_iff, setClosedNeighborSet_empty, Set.mem_empty_iff_false, or_self,
    eq_bot_iff_forall_not_adj]

/-- Every vertex subset is isolating in the edgeless graph `⊥`. -/
@[simp]
theorem isIsolatingSet_bot (S : Set V) : (⊥ : SimpleGraph V).IsIsolatingSet S :=
  fun _ _ hadj ↦ False.elim hadj

/-- Upward monotonicity of `IsIsolatingSet` in `S`. -/
theorem IsIsolatingSet.mono {G : SimpleGraph V} {S T : Set V} (hS : G.IsIsolatingSet S)
    (hST : S ⊆ T) : G.IsIsolatingSet T := by
  have hmem : ∀ x ∈ G.setClosedNeighborSet S, x ∈ G.setClosedNeighborSet T := fun _ h ↦
    (mem_setClosedNeighborSet G T _).mpr ((mem_setClosedNeighborSet G S _).mp h |>.imp
      (fun hm ↦ hST hm) fun ⟨w, hw, hwu⟩ ↦ ⟨w, hST hw, hwu⟩)
  exact fun _ _ hadj ↦ (hS hadj).imp (hmem _) (hmem _)

/-- Every ordinary dominating set is an isolating set. -/
theorem IsIsolatingSet.of_isDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsDominatingSet S) : G.IsIsolatingSet S := by
  rw [isIsolatingSet_iff_isIndepSet_compl,
    (G.isDominatingSet_iff_setClosedNeighborSet_eq_univ S).mp hS, Set.compl_univ]
  exact Set.pairwise_empty _

private lemma iso_mem_setClosedNeighborSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) (u : V) :
    e u ∈ H.setClosedNeighborSet (e '' S) ↔ u ∈ G.setClosedNeighborSet S := by
  simp only [mem_setClosedNeighborSet, Set.mem_image]
  refine or_congr ⟨fun ⟨x, hx, heq⟩ ↦ e.injective heq ▸ hx, fun hu ↦ ⟨u, hu, rfl⟩⟩
    ⟨fun ⟨_, ⟨x, hx, rfl⟩, hadj⟩ ↦ ⟨x, hx, e.map_adj_iff.mp hadj⟩,
      fun ⟨x, hx, hadj⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, e.map_adj_iff.mpr hadj⟩⟩

/-- Graph isomorphisms preserve and reflect isolating sets. -/
theorem Iso.isIsolatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsIsolatingSet (e '' S) ↔ G.IsIsolatingSet S := by
  refine ⟨fun h u v hadj ↦ ?_, fun h x y hadj ↦ ?_⟩
  · have := h (e.map_adj_iff.mpr hadj)
    rwa [iso_mem_setClosedNeighborSet_image_iff e S u,
      iso_mem_setClosedNeighborSet_image_iff e S v] at this
  · have hadj' : G.Adj (e.symm x) (e.symm y) := e.map_adj_iff.mp (by simpa using hadj)
    have hmem := h hadj'
    rw [← iso_mem_setClosedNeighborSet_image_iff e S (e.symm x),
      ← iso_mem_setClosedNeighborSet_image_iff e S (e.symm y),
      e.apply_symm_apply, e.apply_symm_apply] at hmem
    exact hmem

private lemma edist_le_two_of_mem_setClosedNeighborSet {G : SimpleGraph V} {S : Set V} {w : V}
    (hw : w ∈ G.setClosedNeighborSet S) : ∃ u ∈ S, G.edist w u ≤ 1 := by
  rcases (mem_setClosedNeighborSet G S w).mp hw with hwS | ⟨u, huS, huw⟩
  · exact ⟨w, hwS, by simp⟩
  · exact ⟨u, huS, le_of_eq (edist_eq_one_iff_adj.mpr huw.symm)⟩

/-- In a graph with no isolated vertices, every isolating set is `2`-dominating. -/
theorem IsIsolatingSet.isDistDominatingSet_two {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIsolatingSet S) (hno : ∀ v : V, (G.neighborSet v).Nonempty) :
    G.IsDistDominatingSet 2 S := by
  intro v
  by_cases hv : v ∈ G.setClosedNeighborSet S
  · obtain ⟨u, huS, hle⟩ := edist_le_two_of_mem_setClosedNeighborSet hv
    exact ⟨u, huS, hle.trans (by norm_num)⟩
  · obtain ⟨w, hvw⟩ := hno v
    have hw : w ∈ G.setClosedNeighborSet S := (hS hvw).resolve_left hv
    obtain ⟨u, huS, hle⟩ := edist_le_two_of_mem_setClosedNeighborSet hw
    refine ⟨u, huS, ?_⟩
    calc G.edist v u ≤ G.edist v w + G.edist w u := G.edist_triangle
      _ ≤ 1 + 1 := add_le_add (le_of_eq (edist_eq_one_iff_adj.mpr hvw)) hle
      _ = ((2 : ℕ) : ℕ∞) := by norm_num

/-- In a graph with no isolated vertices, `S` is isolating if and only if `S` is `2`-dominating
and `V \ G.setClosedNeighborSet S` is independent. -/
theorem isIsolatingSet_iff_isDistDominatingSet_two_and_isIndepSet_compl {G : SimpleGraph V}
    {S : Set V} (hno : ∀ v : V, (G.neighborSet v).Nonempty) :
    G.IsIsolatingSet S ↔ G.IsDistDominatingSet 2 S ∧ G.IsIndepSet (G.setClosedNeighborSet S)ᶜ :=
  ⟨fun hS ↦ ⟨hS.isDistDominatingSet_two hno, (isIsolatingSet_iff_isIndepSet_compl G S).mp hS⟩,
    fun ⟨_, hind⟩ ↦ (isIsolatingSet_iff_isIndepSet_compl G S).mpr hind⟩

/-- A vertex subset `S : Set V` is an **independent isolating set** of `G` if `S` is both an
independent set and an isolating set of `G`. -/
def IsIndepIsolatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsIndepSet S ∧ G.IsIsolatingSet S

/-- Definitional expansion of `SimpleGraph.IsIndepIsolatingSet`. -/
lemma isIndepIsolatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsIndepIsolatingSet S = (G.IsIndepSet S ∧ G.IsIsolatingSet S) := rfl

/-- Logical characterization of `SimpleGraph.IsIndepIsolatingSet`. -/
@[grind =]
lemma isIndepIsolatingSet_iff {G : SimpleGraph V} {S : Set V} :
    G.IsIndepIsolatingSet S ↔ G.IsIndepSet S ∧ G.IsIsolatingSet S := Iff.rfl

/-- Extract independence from `IsIndepIsolatingSet`. -/
lemma IsIndepIsolatingSet.isIndepSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepIsolatingSet S) : G.IsIndepSet S := hS.1

/-- Extract isolation from `IsIndepIsolatingSet`. -/
lemma IsIndepIsolatingSet.isIsolatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepIsolatingSet S) : G.IsIsolatingSet S := hS.2

/-- Graph isomorphisms preserve and reflect independent isolating sets. -/
theorem Iso.isIndepIsolatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsIndepIsolatingSet (e '' S) ↔ G.IsIndepIsolatingSet S :=
  and_congr (iso_isIndepSet_image_iff e S) (e.isIsolatingSet_image_iff S)

/-- In a graph with no isolated vertices, every independent isolating set is independent
`2`-dominating. -/
theorem IsIndepIsolatingSet.isIndepDistDominatingSet_two {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepIsolatingSet S) (hno : ∀ v : V, (G.neighborSet v).Nonempty) :
    G.IsIndepDistDominatingSet 2 S :=
  ⟨hS.1, hS.2.isDistDominatingSet_two hno⟩

/-- In a graph with no isolated vertices, `S` is an independent isolating set if and only if `S`
is independent `2`-dominating and `V \ G.setClosedNeighborSet S` is independent. -/
theorem isIndepIsolatingSet_iff_isIndepDistDominatingSet_two_and_isIndepSet_compl
    {G : SimpleGraph V} {S : Set V} (hno : ∀ v : V, (G.neighborSet v).Nonempty) :
    G.IsIndepIsolatingSet S ↔
      G.IsIndepDistDominatingSet 2 S ∧ G.IsIndepSet (G.setClosedNeighborSet S)ᶜ := by
  rw [isIndepIsolatingSet_iff, isIndepDistDominatingSet_iff,
    isIsolatingSet_iff_isDistDominatingSet_two_and_isIndepSet_compl hno]
  exact and_assoc.symm

/-- Every finite simple graph admits a finite independent isolating set. -/
theorem exists_isIndepIsolatingSet_of_finite [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsIndepIsolatingSet (S : Set V) := by
  obtain ⟨S, hS⟩ := G.exists_isIndepDistDominatingSet_of_pos le_rfl
  rw [isIndepDistDominatingSet_one_iff] at hS
  exact ⟨S, hS.1, IsIsolatingSet.of_isDominatingSet hS.2⟩

end IsolatingSet

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma edist_pathGraph_four_le_two (v : Fin 4) : (pathGraph 4).edist v 1 ≤ 2 := by
  fin_cases v
  · exact (edist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inl rfl))).le.trans (by norm_num)
  · simp
  · exact (edist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inr rfl))).le.trans (by norm_num)
  · have h32 : (pathGraph 4).Adj 3 2 := pathGraph_adj.mpr (Or.inr rfl)
    have h21 : (pathGraph 4).Adj 2 1 := pathGraph_adj.mpr (Or.inr rfl)
    exact (Walk.cons h32 (Walk.cons h21 Walk.nil)).edist_le

private lemma edist_cycleGraph_five_le_two (v : Fin 5) : (cycleGraph 5).edist v 0 ≤ 2 := by
  have h10 : (cycleGraph 5).Adj 1 0 := by decide
  have h40 : (cycleGraph 5).Adj 4 0 := by decide
  fin_cases v
  · simp
  · exact (edist_eq_one_iff_adj.mpr h10).le.trans (by norm_num)
  · exact (Walk.cons (by decide : (cycleGraph 5).Adj 2 1) (Walk.cons h10 Walk.nil)).edist_le
  · exact (Walk.cons (by decide : (cycleGraph 5).Adj 3 4) (Walk.cons h40 Walk.nil)).edist_le
  · exact (edist_eq_one_iff_adj.mpr h40).le.trans (by norm_num)

/-- Positive witness on `P_4`: `{1}` is an independent `2`-dominating set of `pathGraph 4`. -/
theorem isIndepDistDominatingSet_two_pathGraph_four_one :
    (pathGraph 4).IsIndepDistDominatingSet 2 ({1} : Set (Fin 4)) :=
  ⟨Set.pairwise_singleton 1 _, fun v ↦ ⟨1, Set.mem_singleton 1, edist_pathGraph_four_le_two v⟩⟩

/-- Negative witness on `P_4`: `{0}` is not `2`-dominating in `pathGraph 4`
(because `edist 3 0 = 3 > 2`). -/
theorem not_isDistDominatingSet_two_pathGraph_four_zero :
    ¬ (pathGraph 4).IsDistDominatingSet 2 ({0} : Set (Fin 4)) := by
  intro hdom
  obtain ⟨u, hu, hle⟩ := hdom 3
  rw [Set.mem_singleton_iff] at hu
  subst hu
  have hgt : (2 : ℕ∞) < (pathGraph 4).edist 3 0 := by
    refine two_lt_edist_iff.mpr ⟨by decide, by simp [pathGraph_adj], ?_⟩
    ext w
    fin_cases w <;> simp [mem_commonNeighbors, pathGraph_adj]
  exact not_lt_of_ge hle (by simpa using hgt)

/-- Exact distance-`2` domination number of `P_4`: `γ_2(P_4) = 1`. -/
theorem distDomNum_pathGraph_four_two : (pathGraph 4).distDomNum 2 = 1 := by
  refine le_antisymm ?_ ((pathGraph 4).one_le_distDomNum_of_nonempty 2)
  have hdom : (pathGraph 4).IsDistDominatingSet 2 (({1} : Finset (Fin 4)) : Set (Fin 4)) := by
    simpa using isIndepDistDominatingSet_two_pathGraph_four_one.isDistDominatingSet
  exact ((pathGraph 4).distDomNum_le_of_isDistDominatingSet hdom).trans_eq (Finset.card_singleton 1)

/-- Exact independent distance-`2` domination number of `P_4`: `i_2(P_4) = 1`. -/
theorem indepDistDomNum_pathGraph_four_two : (pathGraph 4).indepDistDomNum 2 = 1 := by
  refine le_antisymm ?_ ?_
  · have hdom :
        (pathGraph 4).IsIndepDistDominatingSet 2 (({1} : Finset (Fin 4)) : Set (Fin 4)) := by
      simpa using isIndepDistDominatingSet_two_pathGraph_four_one
    exact (indepDistDomNum_le_of_isIndepDistDominatingSet hdom).trans_eq (Finset.card_singleton 1)
  · exact distDomNum_pathGraph_four_two ▸ (pathGraph 4).distDomNum_le_indepDistDomNum_of_pos
      (by decide : 1 ≤ 2)

/-- The bipartition of `P_4` into `{0, 2}` and `{1, 3}` gives a `2`-coloring whose color classes
are both independent `1`-dominating sets of size `2`. -/
theorem partition_pathGraph_four_one :
    ∃ c : Fin 4 → Fin 2, ∀ i : Fin 2, (pathGraph 4).IsIndepDistDominatingSet 1 (c ⁻¹' {i}) := by
  refine ⟨fun x ↦ if x.val % 2 = 0 then 0 else 1, fun i ↦ ?_⟩
  rw [isIndepDistDominatingSet_one_iff]
  refine ⟨fun u hu v hv _ hadj ↦ ?_,
    isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_⟩
  · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hu hv
    fin_cases u <;> fin_cases v <;> fin_cases i <;> simp_all [pathGraph_adj]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hu
    fin_cases u <;> fin_cases i <;>
      first | exact absurd rfl hu | exact ⟨1, rfl, by decide⟩ |
        exact ⟨0, rfl, by decide⟩ | exact ⟨2, rfl, by decide⟩

/-- Sharpness witness for `k = 0`: on `K_2`, `indepDistDomNumENat ⊤ 0 = ⊤`, whereas
`distDomNum ⊤ 0 = 2`. -/
theorem indepDistDomNumENat_top_fin_two_zero :
    (⊤ : SimpleGraph (Fin 2)).indepDistDomNumENat 0 = ⊤ :=
  indepDistDomNumENat_zero_eq_top_of_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)

/-- On `K_2`, `γ_0(K_2) = 2` (illustrating why `indepDistDomNumENat k ≠ ⊤` is needed in
`distDomNum_le_indepDistDomNum`, since `indepDistDomNum (⊤ : SimpleGraph (Fin 2)) 0 = 0`). -/
theorem distDomNum_top_fin_two_zero : (⊤ : SimpleGraph (Fin 2)).distDomNum 0 = 2 := by simp

/-- Separation witness on `C_5`: `{0}` is independent `2`-dominating in `cycleGraph 5`. -/
theorem isIndepDistDominatingSet_two_cycleGraph_five_zero :
    (cycleGraph 5).IsIndepDistDominatingSet 2 ({0} : Set (Fin 5)) :=
  ⟨Set.pairwise_singleton 0 _, fun v ↦ ⟨0, Set.mem_singleton 0, edist_cycleGraph_five_le_two v⟩⟩

/-- Separation witness on `C_5`: `{0}` is NOT an isolating set in `cycleGraph 5`
(the edge `{2, 3}` lies outside `N[{0}] = {0, 1, 4}`). -/
theorem not_isIsolatingSet_cycleGraph_five_zero :
    ¬ (cycleGraph 5).IsIsolatingSet ({0} : Set (Fin 5)) := by
  intro hiso
  have hnot : ∀ x : Fin 5, x ≠ 0 → ¬ (cycleGraph 5).Adj 0 x →
      x ∉ (cycleGraph 5).setClosedNeighborSet {0} := by
    intro x hx0 h0x hx
    rcases (mem_setClosedNeighborSet _ _ _).mp hx with rfl | ⟨u, hu, hux⟩
    · exact hx0 rfl
    · rw [Set.mem_singleton_iff] at hu; subst hu; exact h0x hux
  rcases hiso (by decide : (cycleGraph 5).Adj 2 3) with h2 | h3
  · exact hnot 2 (by decide) (by decide) h2
  · exact hnot 3 (by decide) (by decide) h3

/-- Sharpness witness on `⊥ : SimpleGraph (Fin 2)`: `{0}` is an independent isolating set. -/
theorem isIndepIsolatingSet_bot_fin_two_zero :
    (⊥ : SimpleGraph (Fin 2)).IsIndepIsolatingSet ({0} : Set (Fin 2)) :=
  ⟨Set.pairwise_singleton 0 _, isIsolatingSet_bot _⟩

/-- Sharpness witness on `⊥ : SimpleGraph (Fin 2)`: `{0}` is NOT `2`-dominating, showing that
the no-isolated-vertices assumption in `IsIsolatingSet.isDistDominatingSet_two` is necessary. -/
theorem not_isDistDominatingSet_two_bot_fin_two_zero :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsDistDominatingSet 2 ({0} : Set (Fin 2)) := by
  intro hdom
  obtain ⟨u, hu, hle⟩ := hdom 1
  rw [Set.mem_singleton_iff] at hu
  subst hu
  have htop : (⊥ : SimpleGraph (Fin 2)).edist 1 0 = ⊤ := edist_bot_of_ne (by decide)
  rw [htop] at hle
  exact not_lt_of_ge hle (ENat.natCast_lt_top 2)

end Witnesses

end SimpleGraph
