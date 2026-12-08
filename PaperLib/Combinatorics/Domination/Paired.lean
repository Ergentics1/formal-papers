module

public import PaperLib.Combinatorics.SimpleGraph.DistinguishingColoring.Basic
public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic

/-!
# Paired Domination, Asymptotic Constants, and Minimum-Degree Conjectures

Reusable foundations for paired domination on `SimpleGraph`: paired dominating sets, extended and
finite paired domination numbers, isolate-free feasibility via maximal matchings, disjoint-union
and connected-component additivity, minimum-degree edge-deletion reduction, the benchmark class
$\mathcal{G}_k$ and asymptotic constant $c_{\mathrm{pdom},k}$, and the canonical minimum-degree-$4$
and bipartite $4$-regular conjectures with $K_{4,4}$ and Petersen witnesses.

## Main declarations

- **Paired dominating sets**: `SimpleGraph.IsPairedDominatingSet`,
  `SimpleGraph.setClosedNeighborSet_eq_setNeighborSet_of_isPerfectMatching`,
  `SimpleGraph.isPairedDominatingSet_iff_setNeighborSet_eq_univ`,
  `SimpleGraph.isPairedDominatingSet_iff_exists_isMatching`,
  `SimpleGraph.isPairedDominatingSet_iff_exists_isOneFactor`,
  `SimpleGraph.exists_isPerfectMatching_induce_union`,
  `SimpleGraph.exists_isPerfectMatching_induce_pair_iff`,
  `SimpleGraph.exists_isPerfectMatching_induce_pair`,
  `SimpleGraph.exists_isPerfectMatching_induce_four`,
  `SimpleGraph.exists_isPerfectMatching_induce_biUnion_pair`,
  `SimpleGraph.IsPairedDominatingSet.even_card`, `SimpleGraph.IsPairedDominatingSet.of_le`,
  `SimpleGraph.Iso.isPairedDominatingSet_image_iff`, `SimpleGraph.isPairedDominatingSet_sum_iff`,
  `SimpleGraph.isPairedDominatingSet_sigmaGraph_iff`,
  `SimpleGraph.exists_isPairedDominatingSet_iff_forall_not_isIsolated`.
- **Paired domination numbers**: `SimpleGraph.epairedDominationNumber`,
  `SimpleGraph.pairedDominationNumber`,
  `SimpleGraph.pairedDominationNumber_eq_toNat_epairedDominationNumber`,
  `SimpleGraph.cast_pairedDominationNumber_eq_epairedDominationNumber`,
  `SimpleGraph.even_pairedDominationNumber`, `SimpleGraph.pairedDominationNumber_anti`,
  `SimpleGraph.pairedDominationNumber_bot_lt_top_fin_two`,
  `SimpleGraph.epairedDominationNumber_sum`, `SimpleGraph.pairedDominationNumber_sum`,
  `SimpleGraph.pairedDominationNumber_sigmaGraph`,
  `SimpleGraph.pairedDominationNumber_eq_sum_connectedComponents`,
  `SimpleGraph.pairedDominationNumber_top`,
  `SimpleGraph.pairedDominationNumber_completeBipartiteGraph`,
  `SimpleGraph.exists_le_minDegree_eq_and_isIndepSet_highDegree`.
- **Class $\mathcal{G}_k$, $c_{\mathrm{pdom},k}$, and conjectures**:
  `SimpleGraph.IsInPairedDomClass`, `SimpleGraph.isInPairedDomClass_one_iff`,
  `SimpleGraph.isInPairedDomClass_iff_of_two_le`, `SimpleGraph.pairedDominationConst`,
  `SimpleGraph.pairedDominationConst_le_iff`, `SimpleGraph.div_card_le_pairedDominationConst`,
  `SimpleGraph.pairedDominationNumber_le_pairedDominationConst_mul_card`,
  `SimpleGraph.PairedDomFourSeventhFor`, `SimpleGraph.PairedDomMinDegreeFourConjecture`,
  `SimpleGraph.PairedDomMinDegreeFourConjecture.pairedDominationConst_four_le`,
  `SimpleGraph.PairedDomHalfFor`, `SimpleGraph.BipartiteFourRegularPairedDomConjecture`,
  `SimpleGraph.isRegularOfDegree_completeBipartiteGraph_fin_four`,
  `SimpleGraph.pairedDominationNumber_completeBipartiteGraph_fin_four`,
  `SimpleGraph.pairedDomHalfFor_completeBipartiteGraph_fin_four`,
  `SimpleGraph.pairedDomFourSeventhFor_completeBipartiteGraph_fin_four`,
  `SimpleGraph.minDegree_petersenGraph`, `SimpleGraph.pairedDominationNumber_petersenGraph`,
  `SimpleGraph.not_pairedDomFourSeventhFor_petersenGraph`.
-/

public section

namespace SimpleGraph

/-! ### 1. Paired Dominating Sets -/

section PairedDominatingSets

variable {V W : Type*}

/-- A subset `S : Set V` is a **paired dominating set** of `G` if `S` dominates `G` and
`G.induce S` admits a perfect matching. -/
def IsPairedDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsDominatingSet S ∧ ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching

/-- Definitional expansion of `SimpleGraph.IsPairedDominatingSet`. -/
theorem isPairedDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsPairedDominatingSet S =
      (G.IsDominatingSet S ∧ ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) := by rfl

/-- Logical characterization of `SimpleGraph.IsPairedDominatingSet`. -/
@[grind =]
theorem isPairedDominatingSet_iff {G : SimpleGraph V} {S : Set V} :
    G.IsPairedDominatingSet S ↔
      G.IsDominatingSet S ∧ ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching := by rfl

/-- Every paired dominating set of `G` is a dominating set of `G`. -/
theorem IsPairedDominatingSet.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (h : G.IsPairedDominatingSet S) : G.IsDominatingSet S := h.1

/-- The induced subgraph on a paired dominating set admits a perfect matching. -/
theorem IsPairedDominatingSet.exists_isPerfectMatching {G : SimpleGraph V} {S : Set V}
    (h : G.IsPairedDominatingSet S) : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching := h.2

/-- When `G.induce S` has a perfect matching, `G.setClosedNeighborSet S = G.setNeighborSet S`. -/
theorem setClosedNeighborSet_eq_setNeighborSet_of_isPerfectMatching {G : SimpleGraph V} {S : Set V}
    (h : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) :
    G.setClosedNeighborSet S = G.setNeighborSet S := by
  obtain ⟨M, hM⟩ := h
  rw [Subgraph.isPerfectMatching_iff] at hM
  rw [setClosedNeighborSet_def, Set.union_eq_self_of_subset_right]
  intro u hu; obtain ⟨w, hadj, -⟩ := hM ⟨u, hu⟩
  exact (G.mem_setNeighborSet S u).mpr ⟨w.1, w.2, (M.adj_sub hadj).symm⟩

/-- `Finset` specialization of `setClosedNeighborSet_eq_setNeighborSet_of_isPerfectMatching`. -/
theorem finsetClosedNeighborFinset_eq_finsetNeighborFinset_of_isPerfectMatching
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (h : ∃ M : (G.induce (S : Set V)).Subgraph, M.IsPerfectMatching) :
    G.finsetClosedNeighborFinset S = G.finsetNeighborFinset S := by
  rw [← Finset.coe_inj, coe_finsetClosedNeighborFinset, coe_finsetNeighborFinset]
  exact setClosedNeighborSet_eq_setNeighborSet_of_isPerfectMatching h

/-- Open-neighborhood characterization of `SimpleGraph.IsPairedDominatingSet`. -/
theorem isPairedDominatingSet_iff_setNeighborSet_eq_univ {G : SimpleGraph V} {S : Set V} :
    G.IsPairedDominatingSet S ↔
      G.setNeighborSet S = Set.univ ∧ ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching := by
  rw [isPairedDominatingSet_iff, isDominatingSet_iff_setClosedNeighborSet_eq_univ]
  exact and_congr_left fun hM ↦ by
    rw [setClosedNeighborSet_eq_setNeighborSet_of_isPerfectMatching hM]

private lemma exists_isPerfectMatching_induce_iff_exists_isMatching {G : SimpleGraph V}
    {S : Set V} : (∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) ↔
      ∃ M : G.Subgraph, M.verts = S ∧ M.IsMatching := by
  constructor
  · rintro ⟨M, hM, hspan⟩
    refine ⟨M.map (Embedding.induce S).toHom, ?_,
      hM.map (Embedding.induce S).toHom Subtype.val_injective⟩
    rw [Subgraph.map_verts, hspan.verts_eq_univ]; ext; simp
  · rintro ⟨M, rfl, hM⟩
    let N : (G.induce M.verts).Subgraph :=
      { verts := Set.univ, Adj := fun x y ↦ M.Adj x.1 y.1, adj_sub := fun h ↦ M.adj_sub h,
        edge_vert := fun _ ↦ trivial, symm := ⟨fun _ _ h ↦ h.symm⟩ }
    refine ⟨N, Subgraph.isPerfectMatching_iff.mpr fun x ↦ ?_⟩
    obtain ⟨w, hw, huniq⟩ := hM x.2
    exact ⟨⟨w, M.edge_vert hw.symm⟩, hw, fun y hy ↦ Subtype.ext (huniq y.1 hy)⟩

/-- Ambient-matching characterization of `SimpleGraph.IsPairedDominatingSet`. -/
theorem isPairedDominatingSet_iff_exists_isMatching {G : SimpleGraph V} {S : Set V} :
    G.IsPairedDominatingSet S ↔
      G.IsDominatingSet S ∧ ∃ M : G.Subgraph, M.verts = S ∧ M.IsMatching := by
  rw [isPairedDominatingSet_iff, exists_isPerfectMatching_induce_iff_exists_isMatching]

/-- Involution (`1`-factor) characterization of `SimpleGraph.IsPairedDominatingSet`. -/
theorem isPairedDominatingSet_iff_exists_isOneFactor {G : SimpleGraph V} {S : Set V} :
    G.IsPairedDominatingSet S ↔
      G.IsDominatingSet S ∧ ∃ μ : S → S, (G.induce S).IsOneFactor μ := by
  rw [isPairedDominatingSet_iff, ← exists_isOneFactor_iff_exists_isPerfectMatching]

/-- Disjoint sets whose induced subgraphs have perfect matchings combine on their union. -/
theorem exists_isPerfectMatching_induce_union {G : SimpleGraph V} {D S : Set V}
    (hdisj : Disjoint D S) (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hS : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) :
    ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching := by
  rw [exists_isPerfectMatching_induce_iff_exists_isMatching] at hD hS ⊢
  obtain ⟨M₁, rfl, hM₁⟩ := hD; obtain ⟨M₂, rfl, hM₂⟩ := hS
  exact ⟨M₁ ⊔ M₂, rfl, hM₁.sup hM₂ (by rwa [hM₁.support_eq_verts, hM₂.support_eq_verts])⟩

/-- `Finset` union version of `exists_isPerfectMatching_induce_union`. -/
theorem exists_isPerfectMatching_induce_coe_union [DecidableEq V] {G : SimpleGraph V}
    {D S : Finset V} (hdisj : Disjoint D S)
    (hD : ∃ M : (G.induce (D : Set V)).Subgraph, M.IsPerfectMatching)
    (hS : ∃ M : (G.induce (S : Set V)).Subgraph, M.IsPerfectMatching) :
    ∃ M : (G.induce ((D ∪ S : Finset V) : Set V)).Subgraph, M.IsPerfectMatching := by
  rw [Finset.coe_union]
  exact exists_isPerfectMatching_induce_union (Finset.disjoint_coe.mpr hdisj) hD hS

@[simp]
theorem isPairedDominatingSet_empty_iff {G : SimpleGraph V} :
    G.IsPairedDominatingSet ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ G.isDominatingSet_empty_iff.mp h.isDominatingSet, fun hE ↦
    ⟨G.isDominatingSet_empty_iff.mpr hE, ⊥, Subgraph.isPerfectMatching_iff.mpr fun x ↦ x.2.elim⟩⟩

/-- The induced subgraph on `{u, v}` admits a perfect matching iff `G.Adj u v`. -/
theorem exists_isPerfectMatching_induce_pair_iff {G : SimpleGraph V} {u v : V} :
    (∃ M : (G.induce ({u, v} : Set V)).Subgraph, M.IsPerfectMatching) ↔ G.Adj u v := by
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun hadj ↦ ⟨⊤, Subgraph.isPerfectMatching_iff.mpr ?_⟩⟩
  · obtain ⟨⟨w, rfl | rfl⟩, hMw, -⟩ :=
        Subgraph.isPerfectMatching_iff.mp hM ⟨u, Set.mem_insert u {v}⟩
    · exact (G.irrefl (M.adj_sub hMw)).elim
    · exact M.adj_sub hMw
  · rintro ⟨x, rfl | hx⟩
    · refine ⟨⟨v, Or.inr rfl⟩, Subgraph.top_adj.mpr hadj, fun ⟨y, hy⟩ hyadj ↦ ?_⟩
      rcases hy with rfl | hy
      · exact (G.irrefl (Subgraph.top_adj.mp hyadj)).elim
      · exact Subtype.ext (Set.mem_singleton_iff.mp hy)
    · obtain rfl := Set.mem_singleton_iff.mp hx
      refine ⟨⟨u, Or.inl rfl⟩, Subgraph.top_adj.mpr hadj.symm, fun ⟨y, hy⟩ hyadj ↦ ?_⟩
      rcases hy with rfl | hy
      · rfl
      · obtain rfl := Set.mem_singleton_iff.mp hy
        exact (G.irrefl (Subgraph.top_adj.mp hyadj)).elim

/-- Any adjacent pair `{u, v}` induces a subgraph admitting a perfect matching. -/
theorem exists_isPerfectMatching_induce_pair {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    ∃ M : (G.induce ({u, v} : Set V)).Subgraph, M.IsPerfectMatching :=
  exists_isPerfectMatching_induce_pair_iff.mpr hadj

/-- Two vertex-disjoint edges `{a, b}` and `{c, d}` induce a subgraph admitting a perfect
matching on `{a, b, c, d}`. -/
theorem exists_isPerfectMatching_induce_four {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ M : (G.induce ({a, b, c, d} : Set V)).Subgraph, M.IsPerfectMatching := by
  have heq : ({a, b, c, d} : Set V) = ({a, b} : Set V) ∪ ({c, d} : Set V) := by
    ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]
  have hdisj : Disjoint ({a, b} : Set V) ({c, d} : Set V) := by
    simp only [Set.disjoint_left, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x (rfl | rfl) (rfl | rfl)
    · exact hac rfl
    · exact had rfl
    · exact hbc rfl
    · exact hbd rfl
  rw [heq]
  exact exists_isPerfectMatching_induce_union hdisj
    (exists_isPerfectMatching_induce_pair hab) (exists_isPerfectMatching_induce_pair hcd)

/-- A pairwise disjoint `Finset.biUnion` of edges induces a subgraph admitting a perfect
matching. -/
theorem exists_isPerfectMatching_induce_biUnion_pair {ι : Type*} [DecidableEq V]
    {G : SimpleGraph V} {I : Finset ι} {f g : ι → V} (hadj : ∀ i ∈ I, G.Adj (f i) (g i))
    (hdisj : (I : Set ι).PairwiseDisjoint fun i ↦ ({f i, g i} : Finset V)) :
    ∃ M : (G.induce ((I.biUnion fun i ↦ ({f i, g i} : Finset V)) : Set V)).Subgraph,
      M.IsPerfectMatching := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨⊥, Subgraph.isPerfectMatching_iff.mpr fun x ↦ (by simpa using x.2 : False).elim⟩
  | insert i₀ J hi₀ ih =>
    rw [Finset.biUnion_insert]
    have hadj₀ : G.Adj (f i₀) (g i₀) := hadj i₀ (Finset.mem_insert_self i₀ J)
    have hadjJ : ∀ j ∈ J, G.Adj (f j) (g j) :=
      fun j hj ↦ hadj j (Finset.mem_insert_of_mem hj)
    have hdisjJ : (J : Set ι).PairwiseDisjoint fun i ↦ ({f i, g i} : Finset V) :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i₀ J))
    have hdisj₀ : Disjoint ({f i₀, g i₀} : Finset V)
        (J.biUnion fun j ↦ ({f j, g j} : Finset V)) :=
      Finset.disjoint_right.mpr fun x hx hxi₀ ↦ by
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
        exact Finset.disjoint_left.mp
          (hdisj (Finset.mem_insert_self i₀ J) (Finset.mem_insert_of_mem hj)
            (fun h ↦ hi₀ (h ▸ hj))) hxi₀ hxj
    have hpair : ∃ M : (G.induce (({f i₀, g i₀} : Finset V) : Set V)).Subgraph,
        M.IsPerfectMatching := by
      rw [Finset.coe_pair]
      exact exists_isPerfectMatching_induce_pair hadj₀
    exact exists_isPerfectMatching_induce_coe_union hdisj₀ hpair (ih hadjJ hdisjJ)

/-- `{u, v}` is a paired dominating set of `G` iff `G.Adj u v` and `{u, v}` dominates `G`. -/
theorem isPairedDominatingSet_pair_iff {G : SimpleGraph V} {u v : V} :
    G.IsPairedDominatingSet ({u, v} : Set V) ↔ G.Adj u v ∧ G.IsDominatingSet ({u, v} : Set V) := by
  rw [isPairedDominatingSet_iff, exists_isPerfectMatching_induce_pair_iff, and_comm]

/-- Every finite paired dominating set has even cardinality. -/
theorem IsPairedDominatingSet.even_card {G : SimpleGraph V} {S : Finset V}
    (h : G.IsPairedDominatingSet (S : Set V)) : Even S.card := by
  obtain ⟨M, hM⟩ := h.exists_isPerfectMatching; simpa using hM.even_card

/-- Spanning-subgraph monotonicity for paired dominating sets. -/
theorem IsPairedDominatingSet.of_le {G H : SimpleGraph V} {S : Set V}
    (hS : G.IsPairedDominatingSet S) (hle : G ≤ H) : H.IsPairedDominatingSet S := by
  rw [isPairedDominatingSet_iff_exists_isOneFactor] at hS ⊢
  obtain ⟨hdom, μ, hμ⟩ := hS; exact ⟨hdom.of_le hle, μ, hμ.mono_graph fun _ _ h ↦ hle h⟩

/-- Graph isomorphisms preserve and reflect paired dominating sets. -/
theorem Iso.isPairedDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsPairedDominatingSet (e '' S) ↔ G.IsPairedDominatingSet S := by
  rw [isPairedDominatingSet_iff_exists_isOneFactor, isPairedDominatingSet_iff_exists_isOneFactor,
    e.isDominatingSet_image_iff]
  refine and_congr_right fun _ ↦ ?_
  let eS : G.induce S ≃g H.induce (e '' S) :=
    { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨e.symm y.1, by obtain ⟨x, hx, heq⟩ := y.2; rw [← heq]; simpa using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {_ _} ↦ e.map_adj_iff }
  exact eS.exists_isOneFactor_iff.symm

private lemma pullback_isOneFactor {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {S : Set β} {μ : S → S} (hμ : (H.induce S).IsOneFactor μ) {ι : α → β}
    (hι : Function.Injective ι)
    (hclosed : ∀ x : ι ⁻¹' S, ∃ y : ι ⁻¹' S, μ ⟨ι x.1, x.2⟩ = ⟨ι y.1, y.2⟩)
    (hadj : ∀ x y : α, H.Adj (ι x) (ι y) → G.Adj x y) :
    ∃ f : ι ⁻¹' S → ι ⁻¹' S, (G.induce (ι ⁻¹' S)).IsOneFactor f := by
  classical
  choose f hf using hclosed
  refine ⟨f, ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · have h3 : (⟨ι (f (f x)).1, (f (f x)).2⟩ : S) = ⟨ι x.1, x.2⟩ := by
      rw [← hf (f x), ← hf x, hμ.apply_apply]
    exact Subtype.ext (hι (congrArg Subtype.val h3))
  · have h := hμ.adj ⟨ι x.1, x.2⟩
    have hval : (μ ⟨ι x.1, x.2⟩).1 = ι (f x).1 := congrArg Subtype.val (hf x)
    exact hadj x.1 (f x).1 (hval ▸ h)

/-- `S` is paired dominating in `G ⊕g H` iff its preimages are paired dominating in `G` and `H`. -/
@[simp]
theorem isPairedDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    (G ⊕g H).IsPairedDominatingSet S ↔
      G.IsPairedDominatingSet (Sum.inl ⁻¹' S) ∧ H.IsPairedDominatingSet (Sum.inr ⁻¹' S) := by
  simp only [isPairedDominatingSet_iff_exists_isOneFactor, isDominatingSet_sum_iff]
  refine ⟨fun ⟨⟨hdomG, hdomH⟩, μ, hμ⟩ ↦ ⟨⟨hdomG, ?_⟩, ⟨hdomH, ?_⟩⟩,
    fun ⟨⟨hdomG, μ₁, hμ₁⟩, ⟨hdomH, μ₂, hμ₂⟩⟩ ↦ ⟨⟨hdomG, hdomH⟩, ?_⟩⟩
  · refine pullback_isOneFactor hμ Sum.inl_injective (fun x ↦ ?_) fun _ _ h ↦ sum_adj_inl.mp h
    have hadj : (G ⊕g H).Adj (.inl x.1) (μ ⟨.inl x.1, x.2⟩).1 := hμ.adj ⟨.inl x.1, x.2⟩
    rcases hμx : μ ⟨.inl x.1, x.2⟩ with ⟨u | w, hmem⟩
    · exact ⟨⟨u, hmem⟩, rfl⟩
    · rw [hμx] at hadj; simp at hadj
  · refine pullback_isOneFactor hμ Sum.inr_injective (fun x ↦ ?_) fun _ _ h ↦ sum_adj_inr.mp h
    have hadj : (G ⊕g H).Adj (.inr x.1) (μ ⟨.inr x.1, x.2⟩).1 := hμ.adj ⟨.inr x.1, x.2⟩
    rcases hμx : μ ⟨.inr x.1, x.2⟩ with ⟨u | w, hmem⟩
    · rw [hμx] at hadj; simp at hadj
    · exact ⟨⟨w, hmem⟩, rfl⟩
  · refine ⟨fun x ↦ match x with
      | ⟨.inl u, hu⟩ => ⟨.inl (μ₁ ⟨u, hu⟩).1, (μ₁ ⟨u, hu⟩).2⟩
      | ⟨.inr w, hw⟩ => ⟨.inr (μ₂ ⟨w, hw⟩).1, (μ₂ ⟨w, hw⟩).2⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨u | w, hmem⟩
      · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (hμ₁.apply_apply ⟨u, hmem⟩)))
      · exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val (hμ₂.apply_apply ⟨w, hmem⟩)))
    · rintro ⟨u | w, hmem⟩
      · exact show (G ⊕g H).Adj (.inl u) (.inl (μ₁ ⟨u, hmem⟩).1) from
          sum_adj_inl.mpr (hμ₁.adj ⟨u, hmem⟩)
      · exact show (G ⊕g H).Adj (.inr w) (.inr (μ₂ ⟨w, hmem⟩).1) from
          sum_adj_inr.mpr (hμ₂.adj ⟨w, hmem⟩)

/-- `s.disjSum t` is paired dominating in `G ⊕g H` iff `s` and `t` are paired dominating. -/
theorem isPairedDominatingSet_sum_disjSum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (s : Finset V) (t : Finset W) :
    (G ⊕g H).IsPairedDominatingSet ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) ↔
      G.IsPairedDominatingSet (s : Set V) ∧ H.IsPairedDominatingSet (t : Set W) := by
  have hl : Sum.inl ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (s : Set V) := by
    ext; simp
  have hr : Sum.inr ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (t : Set W) := by
    ext; simp
  rw [isPairedDominatingSet_sum_iff, hl, hr]

/-- `S` is paired dominating in `sigmaGraph G` iff each fiber is paired dominating in `G i`. -/
@[simp]
theorem isPairedDominatingSet_sigmaGraph_iff {ι : Type*} {U : ι → Type*}
    (G : ∀ i, SimpleGraph (U i)) (S : Set (Σ i, U i)) :
    (sigmaGraph G).IsPairedDominatingSet S ↔
      ∀ i, (G i).IsPairedDominatingSet (Sigma.mk i ⁻¹' S) := by
  simp only [isPairedDominatingSet_iff_exists_isOneFactor, isDominatingSet_sigmaGraph_iff,
    forall_and]
  refine and_congr_right fun _ ↦ ⟨fun ⟨μ, hμ⟩ i ↦ ?_, fun hfib ↦ ?_⟩
  · refine pullback_isOneFactor hμ sigma_mk_injective (fun x ↦ ?_) fun a b h ↦
      (sigmaGraph_adj_mk_mk G a b).mp h
    have hadj : (sigmaGraph G).Adj ⟨i, x.1⟩ (μ ⟨⟨i, x.1⟩, x.2⟩).1 := hμ.adj ⟨⟨i, x.1⟩, x.2⟩
    rcases hμx : μ ⟨⟨i, x.1⟩, x.2⟩ with ⟨⟨j, y⟩, hmem⟩
    rw [hμx] at hadj; obtain ⟨rfl, -⟩ := (sigmaGraph_adj_mk G x.1 y).mp hadj
    exact ⟨⟨y, hmem⟩, rfl⟩
  · classical
    choose f hf using hfib
    refine ⟨fun x ↦ ⟨⟨x.1.1, (f x.1.1 ⟨x.1.2, x.2⟩).1⟩, (f x.1.1 ⟨x.1.2, x.2⟩).2⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨⟨i, u⟩, hu⟩
      exact Subtype.ext (congrArg (Sigma.mk i)
        (congrArg Subtype.val ((hf i).apply_apply ⟨u, hu⟩)))
    · rintro ⟨⟨i, u⟩, hu⟩
      exact (sigmaGraph_adj_mk_mk G u (f i ⟨u, hu⟩).1).mpr ((hf i).adj ⟨u, hu⟩)

/-- Any graph admitting a paired dominating set has no isolated vertices. -/
theorem IsPairedDominatingSet.not_isIsolated {G : SimpleGraph V} {S : Set V}
    (h : G.IsPairedDominatingSet S) (v : V) : ¬ G.IsIsolated v := by
  have huniv := (isPairedDominatingSet_iff_setNeighborSet_eq_univ.mp h).1
  obtain ⟨u, _, hadj⟩ := (G.mem_setNeighborSet S v).mp (huniv ▸ Set.mem_univ v)
  exact hadj.not_isIsolated_right

/-- A finite graph `G` admits a paired dominating set iff `G` has no isolated vertices. -/
theorem exists_isPairedDominatingSet_iff_forall_not_isIsolated [Finite V] (G : SimpleGraph V) :
    (∃ S : Finset V, G.IsPairedDominatingSet (S : Set V)) ↔ ∀ v : V, ¬ G.IsIsolated v := by
  refine ⟨fun ⟨S, hS⟩ v ↦ hS.not_isIsolated v, fun hnoIso ↦ ?_⟩
  classical
  cases nonempty_fintype V
  let ℱ : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ ∃ M : G.Subgraph, M.verts = (S : Set V) ∧ M.IsMatching
  have hemp : ∅ ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⊥, by simp, fun _ hv ↦ hv.elim⟩
  obtain ⟨S, hSℱ, hmax⟩ := ℱ.exists_max_image Finset.card ⟨∅, hemp⟩
  obtain ⟨M, hMverts, hM⟩ := (Finset.mem_filter.mp hSℱ).2
  refine ⟨S, isPairedDominatingSet_iff_exists_isMatching.mpr
    ⟨isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_, M, hMverts, hM⟩⟩
  by_contra! hnone
  obtain ⟨w, hadj⟩ := exists_adj_iff_not_isIsolated.mpr (hnoIso u)
  have hwS : w ∉ (S : Set V) := fun hw ↦ hnone w hw hadj
  let S' : Finset V := S ∪ {u, w}
  have hdisj : Disjoint (S : Set V) ({u, w} : Set V) :=
    Set.disjoint_right.mpr fun _ hx ↦ hx.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hwS)
  have hM' : (M ⊔ G.subgraphOfAdj hadj).IsMatching := hM.sup
    (Subgraph.IsMatching.subgraphOfAdj hadj)
    (by rwa [hM.support_eq_verts, (Subgraph.IsMatching.subgraphOfAdj hadj).support_eq_verts,
      hMverts, subgraphOfAdj_verts])
  have hle : S'.card ≤ S.card := hmax S' (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, M ⊔ G.subgraphOfAdj hadj, by simp [S', hMverts, subgraphOfAdj_verts], hM'⟩)
  have hcard : S'.card = S.card + 2 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_coe.mp (by simpa using hdisj)),
      Finset.card_pair hadj.ne]
  omega

end PairedDominatingSets

/-! ### 2. Extended and Finite Paired Domination Numbers -/

section PairedDominationNumbers

variable {V W : Type*}

/-- Extended paired domination number $\widehat{\gamma}_{\mathrm{pr}}(G) \in \mathbb{N} \cup
\{\infty\}$ (`⊤` when `G` admits no paired dominating set). -/
noncomputable def epairedDominationNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (S : Set V) (_ : G.IsPairedDominatingSet S), S.encard

/-- Paired domination number $\gamma_{\mathrm{pr}}(G) \in \mathbb{N}$ of a finite simple graph `G`
(`0` when `G` has isolated vertices). -/
noncomputable def pairedDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | k ≤ Fintype.card V ∧ ∃ S : Finset V, G.IsPairedDominatingSet (S : Set V) ∧
    S.card = k}

/-- Definitional expansion of `SimpleGraph.epairedDominationNumber`. -/
theorem epairedDominationNumber_def (G : SimpleGraph V) :
    G.epairedDominationNumber = ⨅ (S : Set V) (_ : G.IsPairedDominatingSet S), S.encard := by
  rfl

/-- Unfolding characterization of `SimpleGraph.pairedDominationNumber`. -/
theorem pairedDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.pairedDominationNumber =
      sInf {k : ℕ | ∃ S : Finset V, G.IsPairedDominatingSet (S : Set V) ∧ S.card = k} := by
  rw [pairedDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

private lemma pairedDominationNumber_eq_zero_of_not_forall_not_isIsolated [Fintype V]
    {G : SimpleGraph V} (h : ¬ ∀ v, ¬ G.IsIsolated v) : G.pairedDominationNumber = 0 := by
  have hempty : {k : ℕ | ∃ S : Finset V, G.IsPairedDominatingSet (S : Set V) ∧ S.card = k} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨S, hS, _⟩ ↦ h fun v ↦ hS.not_isIsolated v
  rw [pairedDominationNumber_def, hempty, Nat.sInf_empty]

/-- Every finite isolate-free graph has a paired dominating finset of minimum cardinality. -/
theorem exists_isPairedDominatingSet_card_eq_pairedDominationNumber [Fintype V]
    {G : SimpleGraph V} (h : ∀ v, ¬ G.IsIsolated v) :
    ∃ S : Finset V, G.IsPairedDominatingSet (S : Set V) ∧ S.card = G.pairedDominationNumber := by
  obtain ⟨S, hS⟩ := (exists_isPairedDominatingSet_iff_forall_not_isIsolated G).mpr h
  have hne : {k : ℕ | ∃ T : Finset V, G.IsPairedDominatingSet (T : Set V) ∧ T.card = k}.Nonempty :=
    ⟨S.card, S, hS, rfl⟩
  rw [pairedDominationNumber_def]; exact Nat.sInf_mem hne

/-- Any paired dominating finset of `G` has cardinality at least `G.pairedDominationNumber`. -/
theorem pairedDominationNumber_le_of_isPairedDominatingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsPairedDominatingSet (S : Set V)) :
    G.pairedDominationNumber ≤ S.card := by
  rw [pairedDominationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- When `G` is finite and isolate-free, `(G.pairedDominationNumber : ℕ∞)` equals
`G.epairedDominationNumber`. -/
theorem cast_pairedDominationNumber_eq_epairedDominationNumber [Fintype V] {G : SimpleGraph V}
    (h : ∀ v, ¬ G.IsIsolated v) :
    (G.pairedDominationNumber : ℕ∞) = G.epairedDominationNumber := by
  classical
  obtain ⟨S₀, hS₀, hcard₀⟩ := exists_isPairedDominatingSet_card_eq_pairedDominationNumber h
  refine le_antisymm (le_iInf₂ fun S hS ↦ ?_) ?_
  · have hfin : G.IsPairedDominatingSet (S.toFinset : Set V) := by simpa using hS
    exact (Nat.cast_le.mpr (pairedDominationNumber_le_of_isPairedDominatingSet hfin)).trans_eq
      (by rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset])
  · rw [← hcard₀, ← Set.encard_coe_eq_coe_finsetCard]; exact iInf₂_le (S₀ : Set V) hS₀

/-- On any finite graph `G`, `G.pairedDominationNumber = G.epairedDominationNumber.toNat`. -/
theorem pairedDominationNumber_eq_toNat_epairedDominationNumber [Fintype V]
    (G : SimpleGraph V) : G.pairedDominationNumber = G.epairedDominationNumber.toNat := by
  classical
  by_cases h : ∀ v, ¬ G.IsIsolated v
  · rw [← cast_pairedDominationNumber_eq_epairedDominationNumber h, ENat.toNat_natCast]
  · have htop : G.epairedDominationNumber = ⊤ :=
      iInf₂_eq_top.mpr fun _ hS ↦ (h fun v ↦ hS.not_isIsolated v).elim
    rw [pairedDominationNumber_eq_zero_of_not_forall_not_isIsolated h, htop, ENat.toNat_top]

/-- The paired domination number of any finite graph is even. -/
theorem even_pairedDominationNumber [Fintype V] (G : SimpleGraph V) :
    Even G.pairedDominationNumber := by
  classical
  by_cases h : ∀ v, ¬ G.IsIsolated v
  · obtain ⟨S, hS, hcard⟩ := exists_isPairedDominatingSet_card_eq_pairedDominationNumber h
    exact hcard ▸ hS.even_card
  · rw [pairedDominationNumber_eq_zero_of_not_forall_not_isIsolated h]; exact Even.zero

/-- On any finite isolate-free graph `G`, `G.dominationNumber ≤ G.pairedDominationNumber`. -/
theorem dominationNumber_le_pairedDominationNumber [Fintype V] {G : SimpleGraph V}
    (h : ∀ v, ¬ G.IsIsolated v) : G.dominationNumber ≤ G.pairedDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := exists_isPairedDominatingSet_card_eq_pairedDominationNumber h
  exact hcard ▸ G.dominationNumber_le_of_isDominatingSet hS.isDominatingSet

/-- The paired domination number of a finite graph is at most `Fintype.card V`. -/
theorem pairedDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.pairedDominationNumber ≤ Fintype.card V := by
  classical
  by_cases h : ∀ v, ¬ G.IsIsolated v
  · obtain ⟨S, _, hcard⟩ := exists_isPairedDominatingSet_card_eq_pairedDominationNumber h
    exact hcard ▸ S.card_le_univ
  · rw [pairedDominationNumber_eq_zero_of_not_forall_not_isIsolated h]; exact Nat.zero_le _

/-- Every nonempty finite isolate-free graph has paired domination number at least `2`. -/
theorem two_le_pairedDominationNumber_of_nonempty [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : ∀ v, ¬ G.IsIsolated v) : 2 ≤ G.pairedDominationNumber := by
  have h1 := G.one_le_dominationNumber_of_nonempty.trans
    (dominationNumber_le_pairedDominationNumber h)
  obtain ⟨m, hm⟩ := even_pairedDominationNumber G; omega

@[simp]
theorem pairedDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.pairedDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.pairedDominationNumber_le_card.trans_eq Fintype.card_eq_zero)

/-- Spanning-subgraph antitonicity of `epairedDominationNumber`. -/
theorem epairedDominationNumber_anti {G' G : SimpleGraph V} (hle : G' ≤ G) :
    G.epairedDominationNumber ≤ G'.epairedDominationNumber :=
  iInf₂_mono' fun S hS ↦ ⟨S, hS.of_le hle, le_rfl⟩

/-- Spanning-subgraph antitonicity of `pairedDominationNumber` for isolate-free subgraphs. -/
theorem pairedDominationNumber_anti [Fintype V] {G' G : SimpleGraph V} (hle : G' ≤ G)
    (hG' : ∀ v, ¬ G'.IsIsolated v) : G.pairedDominationNumber ≤ G'.pairedDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := exists_isPairedDominatingSet_card_eq_pairedDominationNumber hG'
  exact (pairedDominationNumber_le_of_isPairedDominatingSet (hS.of_le hle)).trans_eq hcard

/-- Graph isomorphism preserves `epairedDominationNumber`. -/
theorem Iso.epairedDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.epairedDominationNumber = H.epairedDominationNumber := by
  refine le_antisymm (le_iInf₂ fun T hT ↦ ?_) (le_iInf₂ fun S hS ↦ ?_)
  · have himg : e '' (e.symm '' T) = T := by ext; simp
    have hpre : G.IsPairedDominatingSet (e.symm '' T) :=
      (e.isPairedDominatingSet_image_iff _).mp (by rwa [himg])
    exact (iInf₂_le (e.symm '' T) hpre).trans_eq (e.symm.injective.encard_image T)
  · exact (iInf₂_le (e '' S) ((e.isPairedDominatingSet_image_iff S).mpr hS)).trans_eq
      (e.injective.encard_image S)

/-- Graph isomorphism preserves `pairedDominationNumber`. -/
theorem Iso.pairedDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.pairedDominationNumber = H.pairedDominationNumber := by
  rw [pairedDominationNumber_eq_toNat_epairedDominationNumber,
    pairedDominationNumber_eq_toNat_epairedDominationNumber, e.epairedDominationNumber_eq]

private lemma exists_encard_eq_epairedDominationNumber {α : Type*} {G : SimpleGraph α}
    (h : ∃ S : Set α, G.IsPairedDominatingSet S) :
    ∃ S : Set α, G.IsPairedDominatingSet S ∧ S.encard = G.epairedDominationNumber := by
  by_cases htop : G.epairedDominationNumber = ⊤
  · obtain ⟨S, hS⟩ := h
    have hle : G.epairedDominationNumber ≤ S.encard := iInf₂_le S hS
    rw [htop] at hle; exact ⟨S, hS, (top_unique hle).trans htop.symm⟩
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
    by_contra! hnot
    have hgt : ∀ S : Set α, G.IsPairedDominatingSet S → ((m + 1 : ℕ) : ℕ∞) ≤ S.encard :=
      fun S hS ↦ (eq_or_lt_of_le (hm ▸ iInf₂_le S hS)).elim
        (fun heq ↦ (hnot S hS (heq.symm.trans hm)).elim) fun hlt ↦ by
          by_cases hs : S.encard = ⊤
          · simp [hs]
          · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hs; rw [← hk] at hlt ⊢
            exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hlt))
    have hle' : ((m + 1 : ℕ) : ℕ∞) ≤ G.epairedDominationNumber := le_iInf₂ hgt
    rw [← hm] at hle'; exact absurd (ENat.natCast_le_natCast.mp hle') (by omega)

/-- Additivity of `epairedDominationNumber` across binary disjoint sums. -/
theorem epairedDominationNumber_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).epairedDominationNumber =
      G.epairedDominationNumber + H.epairedDominationNumber := by
  refine le_antisymm ?_ (le_iInf₂ fun S hS ↦ ?_)
  · by_cases hG : ∃ S₁ : Set V, G.IsPairedDominatingSet S₁
    · by_cases hH : ∃ S₂ : Set W, H.IsPairedDominatingSet S₂
      · obtain ⟨S₁, hS₁, hmin₁⟩ := exists_encard_eq_epairedDominationNumber hG
        obtain ⟨S₂, hS₂, hmin₂⟩ := exists_encard_eq_epairedDominationNumber hH
        let S : Set (V ⊕ W) := Sum.inl '' S₁ ∪ Sum.inr '' S₂
        have hS : (G ⊕g H).IsPairedDominatingSet S := by
          rw [isPairedDominatingSet_sum_iff, show Sum.inl ⁻¹' S = S₁ by ext; simp [S],
            show Sum.inr ⁻¹' S = S₂ by ext; simp [S]]; exact ⟨hS₁, hS₂⟩
        have hdisj : Disjoint (Sum.inl '' S₁ : Set (V ⊕ W)) (Sum.inr '' S₂) := by
          rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
        rw [← hmin₁, ← hmin₂]
        exact (iInf₂_le S hS).trans_eq <| by
          rw [Set.encard_union_eq hdisj, Sum.inl_injective.encard_image,
            Sum.inr_injective.encard_image]
      · have htop : H.epairedDominationNumber = ⊤ :=
          iInf₂_eq_top.mpr fun S₂ hS₂ ↦ (hH ⟨S₂, hS₂⟩).elim
        rw [htop, add_top]; exact le_top
    · have htop : G.epairedDominationNumber = ⊤ :=
        iInf₂_eq_top.mpr fun S₁ hS₁ ↦ (hG ⟨S₁, hS₁⟩).elim
      rw [htop, top_add]; exact le_top
  · obtain ⟨hSG, hSH⟩ := (isPairedDominatingSet_sum_iff G H S).mp hS
    have hunion : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
      ext x; rcases x with u | w <;> simp
    have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S) : Set (V ⊕ W)) (Sum.inr '' (Sum.inr ⁻¹' S)) :=
      by rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
    have henc : S.encard = (Sum.inl ⁻¹' S).encard + (Sum.inr ⁻¹' S).encard := by
      conv_lhs => rw [hunion]
      rw [Set.encard_union_eq hdisj, Sum.inl_injective.encard_image, Sum.inr_injective.encard_image]
    rw [henc]; exact add_le_add (iInf₂_le _ hSG) (iInf₂_le _ hSH)

/-- Additivity of `pairedDominationNumber` across binary disjoint sums of isolate-free graphs. -/
theorem pairedDominationNumber_sum [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ v, ¬ G.IsIsolated v) (hH : ∀ w, ¬ H.IsIsolated w) :
    (G ⊕g H).pairedDominationNumber = G.pairedDominationNumber + H.pairedDominationNumber := by
  have hGH : ∀ x : V ⊕ W, ¬ (G ⊕g H).IsIsolated x := by
    rintro (v | w)
    · obtain ⟨u, hadj⟩ := exists_adj_iff_not_isIsolated.mpr (hG v)
      exact (sum_adj_inl.mpr hadj).not_isIsolated_left
    · obtain ⟨u, hadj⟩ := exists_adj_iff_not_isIsolated.mpr (hH w)
      exact (sum_adj_inr.mpr hadj).not_isIsolated_left
  refine ENat.natCast_inj.mp ?_
  rw [Nat.cast_add, cast_pairedDominationNumber_eq_epairedDominationNumber hGH,
    cast_pairedDominationNumber_eq_epairedDominationNumber hG,
    cast_pairedDominationNumber_eq_epairedDominationNumber hH, epairedDominationNumber_sum]

/-- Additivity of `pairedDominationNumber` across finite indexed disjoint unions. -/
theorem pairedDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] {G : ∀ i, SimpleGraph (U i)} (hG : ∀ i v, ¬ (G i).IsIsolated v) :
    (sigmaGraph G).pairedDominationNumber = ∑ i : ι, (G i).pairedDominationNumber := by
  classical
  have hnoIso : ∀ x : Σ i, U i, ¬ (sigmaGraph G).IsIsolated x := fun ⟨i, u⟩ ↦ by
    obtain ⟨v, hadj⟩ := exists_adj_iff_not_isIsolated.mpr (hG i u)
    exact ((sigmaGraph_adj_mk_mk G u v).mpr hadj).not_isIsolated_left
  refine le_antisymm ?_ ?_
  · choose f hf hcard using fun i ↦
      exists_isPairedDominatingSet_card_eq_pairedDominationNumber (hG i)
    have hS : (sigmaGraph G).IsPairedDominatingSet
        ((Finset.univ.sigma f : Finset (Σ i, U i)) : Set (Σ i, U i)) := by
      rw [isPairedDominatingSet_sigmaGraph_iff]; intro i
      rw [show Sigma.mk i ⁻¹' ((Finset.univ.sigma f : Finset (Σ i, U i)) : Set (Σ i, U i)) =
        (f i : Set (U i)) by ext; simp]; exact hf i
    exact (pairedDominationNumber_le_of_isPairedDominatingSet hS).trans_eq
      (by simp [Finset.card_sigma, hcard])
  · obtain ⟨S, hS, hcard⟩ := exists_isPairedDominatingSet_card_eq_pairedDominationNumber hnoIso
    have hfib := (isPairedDominatingSet_sigmaGraph_iff G (S : Set (Σ i, U i))).mp hS
    have hle : ∀ i, (G i).pairedDominationNumber ≤
        (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := fun i ↦ by
      have hi := hfib i
      rw [show Sigma.mk i ⁻¹' (S : Set (Σ i, U i)) =
        ((S.preimage (Sigma.mk i) sigma_mk_injective.injOn : Finset (U i)) : Set (U i)) by
        ext; simp] at hi
      exact pairedDominationNumber_le_of_isPairedDominatingSet hi
    have hsum : (Finset.univ.sigma fun i ↦
        S.preimage (Sigma.mk i) sigma_mk_injective.injOn) = S := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq
      (by rw [← Finset.card_sigma, hsum, hcard])

/-- Connected-component additivity of `pairedDominationNumber` for finite isolate-free graphs. -/
theorem pairedDominationNumber_eq_sum_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c]
    (h : ∀ v, ¬ G.IsIsolated v) :
    G.pairedDominationNumber =
      ∑ c : G.ConnectedComponent, c.toSimpleGraph.pairedDominationNumber := by
  have hc : ∀ (c : G.ConnectedComponent) (x : c), ¬ c.toSimpleGraph.IsIsolated x := fun c x ↦ by
    obtain ⟨y, hadj⟩ := exists_adj_iff_not_isIsolated.mpr (h x.1)
    exact ((c.toSimpleGraph_adj x.2 (c.mem_supp_of_adj_mem_supp x.2 hadj)).mpr
      hadj).not_isIsolated_left
  rw [G.connectedComponentSigmaIso.pairedDominationNumber_eq, pairedDominationNumber_sigmaGraph hc]

/-- For `2 ≤ Fintype.card V`, `(⊤ : SimpleGraph V).pairedDominationNumber = 2`. -/
theorem pairedDominationNumber_top [Fintype V] (h : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).pairedDominationNumber = 2 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; have : Nonempty V := ⟨u⟩
  have hnoIso : ∀ x : V, ¬ (⊤ : SimpleGraph V).IsIsolated x := fun x ↦
    if hxu : x = u then hxu ▸ (show (⊤ : SimpleGraph V).Adj u v from huv).not_isIsolated_left
    else (show (⊤ : SimpleGraph V).Adj x u from hxu).not_isIsolated_left
  refine le_antisymm ?_ (two_le_pairedDominationNumber_of_nonempty hnoIso)
  have hpair : (⊤ : SimpleGraph V).IsPairedDominatingSet (({u, v} : Finset V) : Set V) := by
    rw [Finset.coe_pair, isPairedDominatingSet_pair_iff]
    exact ⟨huv, isDominatingSet_iff.mpr fun w ↦ or_iff_not_imp_left.mpr fun hw ↦
      ⟨u, Or.inl rfl, fun h' ↦ hw (Or.inl h')⟩⟩
  exact (pairedDominationNumber_le_of_isPairedDominatingSet hpair).trans_eq (Finset.card_pair huv)

/-- For nonempty finite parts `V` and `W`,
`(completeBipartiteGraph V W).pairedDominationNumber = 2`. -/
theorem pairedDominationNumber_completeBipartiteGraph [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] : (completeBipartiteGraph V W).pairedDominationNumber = 2 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀⟩ := ‹Nonempty W›
  have hnoIso : ∀ x : V ⊕ W, ¬ (completeBipartiteGraph V W).IsIsolated x := fun x ↦
    x.casesOn (fun v ↦ (show (completeBipartiteGraph V W).Adj (.inl v) (.inr w₀) by
      simp).not_isIsolated_left) fun w ↦
      (show (completeBipartiteGraph V W).Adj (.inr w) (.inl v₀) by simp).not_isIsolated_left
  refine le_antisymm ?_ (two_le_pairedDominationNumber_of_nonempty hnoIso)
  have hpair : (completeBipartiteGraph V W).IsPairedDominatingSet
      (({.inl v₀, .inr w₀} : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
    rw [Finset.coe_pair, isPairedDominatingSet_pair_iff]
    exact ⟨by simp, isDominatingSet_iff.mpr fun x ↦ Or.inr (x.casesOn
      (fun _ ↦ ⟨.inr w₀, Or.inr rfl, by simp⟩) fun _ ↦ ⟨.inl v₀, Or.inl rfl, by simp⟩)⟩
  exact (pairedDominationNumber_le_of_isPairedDominatingSet hpair).trans_eq
    (Finset.card_pair Sum.inl_ne_inr)

/-- On `Fin 2`, `(⊥ : SimpleGraph (Fin 2)).pairedDominationNumber = 0`. -/
theorem pairedDominationNumber_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).pairedDominationNumber = 0 :=
  pairedDominationNumber_eq_zero_of_not_forall_not_isIsolated fun h ↦ h 0 IsIsolated.bot

/-- On `Fin 2`, `(⊤ : SimpleGraph (Fin 2)).pairedDominationNumber = 2`. -/
theorem pairedDominationNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).pairedDominationNumber = 2 := pairedDominationNumber_top (by simp)

/-- Sharpness of the isolate-free hypothesis in `pairedDominationNumber_anti`. -/
theorem pairedDominationNumber_bot_lt_top_fin_two :
    (⊥ : SimpleGraph (Fin 2)).pairedDominationNumber <
      (⊤ : SimpleGraph (Fin 2)).pairedDominationNumber := by
  rw [pairedDominationNumber_bot_fin_two, pairedDominationNumber_top_fin_two]; omega

private lemma degree_sub_one_le_deleteEdges_of_adj [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {s : Set (Sym2 V)} [∀ e, Decidable (e ∈ s)] {x z : V} (hadj : H.Adj x z)
    (hs : ∀ y, y ≠ z → s(x, y) ∉ s) : H.degree x - 1 ≤ (H.deleteEdges s).degree x := by
  have hsub : (H.neighborFinset x).erase z ⊆ (H.deleteEdges s).neighborFinset x := fun y hy ↦ by
    rw [Finset.mem_erase, mem_neighborFinset] at hy
    rw [mem_neighborFinset, deleteEdges_adj]; exact ⟨hy.2, hs y hy.1⟩
  rw [← (H.deleteEdges s).card_neighborFinset_eq_degree,
    ← H.card_neighborFinset_eq_degree,
    ← Finset.card_erase_of_mem ((H.mem_neighborFinset x z).mpr hadj)]
  exact Finset.card_le_card hsub

/-- **Minimum-degree edge-deletion reduction**: for `1 ≤ k ≤ G.minDegree`, sequentially deleting
edges between vertices of degree `≥ k + 1` yields `G' ≤ G` with `G'.minDegree = k`,
`G.pairedDominationNumber ≤ G'.pairedDominationNumber`, and `{v | k + 1 ≤ G'.degree v}`
independent in `G'`. -/
theorem exists_le_minDegree_eq_and_isIndepSet_highDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hδ : k ≤ G.minDegree) :
    ∃ G' : SimpleGraph V, ∃ (_ : DecidableRel G'.Adj),
      G' ≤ G ∧ G'.minDegree = k ∧ G.pairedDominationNumber ≤ G'.pairedDominationNumber ∧
      G'.IsIndepSet {v : V | k + 1 ≤ G'.degree v} := by
  have hne : Nonempty V := by by_contra! hE; have := G.minDegree_of_subsingleton; omega
  suffices ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj], H.edgeFinset.card = m →
      k ≤ H.minDegree → ∃ G' : SimpleGraph V, ∃ (_ : DecidableRel G'.Adj), G' ≤ H ∧
        G'.minDegree = k ∧ H.pairedDominationNumber ≤ G'.pairedDominationNumber ∧
        G'.IsIndepSet {v : V | k + 1 ≤ G'.degree v} from this G.edgeFinset.card G rfl hδ
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H _ hm hHδ
    by_cases hindep : H.IsIndepSet {v : V | k + 1 ≤ H.degree v}
    · refine ⟨H, inferInstance, le_rfl, ?_, le_rfl, hindep⟩
      by_contra hne_k; have hk1 : k + 1 ≤ H.minDegree := by omega
      obtain ⟨v₀⟩ := hne; have hv₀ := hk1.trans (H.minDegree_le_degree v₀)
      obtain ⟨w₀, hadj⟩ := exists_adj_iff_not_isIsolated.mpr ((H.degree_pos v₀).mp (by omega))
      exact hindep hv₀ (hk1.trans (H.minDegree_le_degree w₀)) hadj.ne hadj
    · simp only [IsIndepSet, Set.Pairwise, not_forall] at hindep
      obtain ⟨u, hu, v, hv, huv, hadj⟩ := hindep; rw [not_not] at hadj
      change k + 1 ≤ H.degree u at hu; change k + 1 ≤ H.degree v at hv
      classical
      let H₁ : SimpleGraph V := H.deleteEdges {s(u, v)}
      have hle₁ : H₁ ≤ H := H.deleteEdges_le {s(u, v)}
      have hcard_lt : H₁.edgeFinset.card < m := hm ▸ Finset.card_lt_card
        ⟨edgeFinset_mono hle₁, fun hsub ↦ (deleteEdges_adj.mp (H₁.mem_edgeSet.mp
          (mem_edgeFinset.mp (hsub (mem_edgeFinset.mpr hadj))))).2 (Set.mem_singleton _)⟩
      have hdeg₁ : ∀ x : V, k ≤ H₁.degree x := fun x ↦ by
        by_cases hxu : x = u
        · subst hxu
          have hle_c : H.degree x - 1 ≤ H₁.degree x :=
            degree_sub_one_le_deleteEdges_of_adj H hadj fun y hy ↦ by
              simp only [Set.mem_singleton_iff, Sym2.eq_iff]
              exact fun h ↦ h.elim (fun ⟨_, h'⟩ ↦ hy h') (fun ⟨h', _⟩ ↦ huv h')
          omega
        · by_cases hxv : x = v
          · subst hxv
            have hle_c : H.degree x - 1 ≤ H₁.degree x :=
              degree_sub_one_le_deleteEdges_of_adj H hadj.symm fun y hy ↦ by
                simp only [Set.mem_singleton_iff, Sym2.eq_iff]
                exact fun h ↦ h.elim (fun ⟨h', _⟩ ↦ huv h'.symm) (fun ⟨_, h'⟩ ↦ hy h')
            omega
          · have heq : H₁.neighborFinset x = H.neighborFinset x := by
              ext y; simp only [H₁, mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
                Sym2.eq_iff, and_iff_left_iff_imp]
              exact fun _ h ↦ h.elim (fun ⟨h', _⟩ ↦ hxu h') (fun ⟨h', _⟩ ↦ hxv h')
            rw [← H₁.card_neighborFinset_eq_degree, heq, H.card_neighborFinset_eq_degree]
            exact hHδ.trans (H.minDegree_le_degree x)
      have hH₁_noIso : ∀ x : V, ¬ H₁.IsIsolated x := fun x ↦
        (H₁.degree_pos x).mp (Nat.lt_of_lt_of_le hk (hdeg₁ x))
      obtain ⟨G', hdec', hle', hmin', hpdom', hind'⟩ :=
        ih H₁.edgeFinset.card hcard_lt H₁ rfl (H₁.le_minDegree_of_forall_le_degree k hdeg₁)
      exact ⟨G', hdec', hle'.trans hle₁, hmin',
        (pairedDominationNumber_anti hle₁ hH₁_noIso).trans hpdom', hind'⟩

end PairedDominationNumbers

/-! ### 3. Class $\mathcal{G}_k$, Constant $c_{\mathrm{pdom}, k}$, and Open Conjectures -/

section AsymptoticConstAndConjectures

universe u

/-- Membership in $\mathcal{G}_k$: connected finite graphs with `k ≤ G.minDegree` and no isolated
edge. -/
def IsInPairedDomClass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  G.Connected ∧ k ≤ G.minDegree ∧ ¬ PaperLib.SimpleGraph.HasIsolatedEdge G

/-- Definitional expansion of `SimpleGraph.IsInPairedDomClass`. -/
theorem isInPairedDomClass_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    G.IsInPairedDomClass k =
      (G.Connected ∧ k ≤ G.minDegree ∧ ¬ PaperLib.SimpleGraph.HasIsolatedEdge G) := by
  rfl

/-- Logical characterization of `SimpleGraph.IsInPairedDomClass`. -/
@[simp, grind =]
theorem isInPairedDomClass_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} :
    G.IsInPairedDomClass k ↔
      G.Connected ∧ k ≤ G.minDegree ∧ ¬ PaperLib.SimpleGraph.HasIsolatedEdge G := by
  rfl

private lemma isInPairedDomClass_congr_decidable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) (k : ℕ) :
    @IsInPairedDomClass V _ G d₁ k ↔ @IsInPairedDomClass V _ G d₂ k := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma iso_minDegree_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.minDegree = H.minDegree := by
  cases isEmpty_or_nonempty V
  · have : IsEmpty W := e.toEquiv.symm.isEmpty; simp
  · have : Nonempty W := Nonempty.map e ‹Nonempty V›
    refine le_antisymm (H.le_minDegree_of_forall_le_degree _ fun w ↦ ?_)
      (G.le_minDegree_of_forall_le_degree _ fun v ↦ (e.degree_eq v).symm ▸ H.minDegree_le_degree _)
    have hdeg : G.degree (e.symm w) = H.degree w := by simp
    exact hdeg ▸ G.minDegree_le_degree (e.symm w)

/-- Graph isomorphisms preserve and reflect `IsInPairedDomClass`. -/
theorem Iso.isInPairedDomClass_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {k : ℕ} :
    G.IsInPairedDomClass k ↔ H.IsInPairedDomClass k := by
  rw [SimpleGraph.isInPairedDomClass_iff, SimpleGraph.isInPairedDomClass_iff, e.connected_iff,
    iso_minDegree_eq e, PaperLib.SimpleGraph.Iso.hasIsolatedEdge_iff e]

/-- Every graph in $\mathcal{G}_k$ for `1 ≤ k` has no isolated vertices. -/
theorem IsInPairedDomClass.not_isIsolated {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hG : G.IsInPairedDomClass k) (v : V) :
    ¬ G.IsIsolated v :=
  (G.degree_pos v).mp (Nat.lt_of_lt_of_le hk (hG.2.1.trans (G.minDegree_le_degree v)))

/-- The class $\mathcal{G}_1$ consists of connected finite graphs of order at least `3`. -/
theorem isInPairedDomClass_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] : G.IsInPairedDomClass 1 ↔ G.Connected ∧ 3 ≤ Fintype.card V := by
  classical
  rw [isInPairedDomClass_iff]
  refine ⟨fun ⟨hconn, hmin, hnoEdge⟩ ↦ ⟨hconn, ?_⟩, fun ⟨hconn, hcard⟩ ↦ ⟨hconn, ?_, ?_⟩⟩
  · obtain ⟨u⟩ := hconn.nonempty
    obtain ⟨v, hadj⟩ :=
      exists_adj_iff_not_isIsolated.mpr ((G.degree_pos u).mp (hmin.trans (G.minDegree_le_degree u)))
    by_contra! hlt
    have huniv : (Finset.univ : Finset V) = {u, v} := (Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by rw [Finset.card_univ, Finset.card_pair hadj.ne]; omega)).symm
    have hmem_uv : ∀ x : V, x = u ∨ x = v := fun x ↦ by
      simpa using (huniv ▸ Finset.mem_univ x : x ∈ ({u, v} : Finset V))
    exact hnoEdge (PaperLib.SimpleGraph.hasIsolatedEdge_iff.mpr ⟨u, v, hadj,
      Set.ext fun x ↦ ⟨fun hx ↦ (hmem_uv x).elim (fun h ↦ (G.irrefl (h ▸ hx)).elim) id,
        fun hx ↦ hx.symm ▸ hadj⟩,
      Set.ext fun x ↦ ⟨fun hx ↦ (hmem_uv x).elim id (fun h ↦ (G.irrefl (h ▸ hx)).elim),
        fun hx ↦ hx.symm ▸ hadj.symm⟩⟩)
  · have : Nonempty V := hconn.nonempty
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    refine G.le_minDegree_of_forall_le_degree 1 fun x ↦ ?_
    obtain ⟨y, hyx⟩ := exists_ne x; obtain ⟨p⟩ := hconn.preconnected x y
    exact (G.degree_pos x).mpr (p.adj_snd (Walk.not_nil_of_ne hyx.symm)).not_isIsolated_left
  · rw [PaperLib.SimpleGraph.hasIsolatedEdge_iff]
    rintro ⟨u, v, hadj, hu, hv⟩
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({u, v} : Finset V)) (t := Finset.univ)
      (by rw [Finset.card_univ, Finset.card_pair hadj.ne]; exact hcard)
    have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ ({u, v} : Set V) → b ∈ ({u, v} : Set V) := by
      intro a b p ha; induction p with
      | nil => exact ha
      | @cons x y _ hxy _ ih =>
        exact ih (ha.elim (fun h ↦ Or.inr (Set.mem_singleton_iff.mp ((h ▸ hu) ▸ hxy)))
          (fun h ↦ Or.inl (Set.mem_singleton_iff.mp ((h ▸ hv) ▸ hxy))))
    obtain ⟨p⟩ := hconn.preconnected u w; exact hw (by simpa using hwalk p (Or.inl rfl))

/-- For `2 ≤ k`, `G.IsInPairedDomClass k ↔ G.Connected ∧ k ≤ G.minDegree`. -/
theorem isInPairedDomClass_iff_of_two_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) :
    G.IsInPairedDomClass k ↔ G.Connected ∧ k ≤ G.minDegree := by
  rw [isInPairedDomClass_iff]
  refine ⟨fun ⟨hc, hm, _⟩ ↦ ⟨hc, hm⟩, fun ⟨hc, hm⟩ ↦ ⟨hc, hm, ?_⟩⟩
  rw [PaperLib.SimpleGraph.hasIsolatedEdge_iff]
  rintro ⟨u, v, _, hu, _⟩
  classical
  have hns : G.neighborFinset u = {v} := by ext w; simp [mem_neighborFinset, ← mem_neighborSet, hu]
  have hdeg1 : G.degree u = 1 := by
    rw [← G.card_neighborFinset_eq_degree, hns, Finset.card_singleton]
  have := hm.trans (G.minDegree_le_degree u); omega

/-- Asymptotic paired domination constant
$c_{\mathrm{pdom}, k} = \sup_{G \in \mathcal{G}_k} \gamma_{\mathrm{pr}}(G) / |V(G)|$. -/
noncomputable def pairedDominationConst (k : ℕ) : ℝ := by
  classical
  exact sSup {r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsInPairedDomClass k ∧ r = (G.pairedDominationNumber : ℝ) / (n : ℝ)}

/-- Definitional expansion of `SimpleGraph.pairedDominationConst`. -/
theorem pairedDominationConst_def (k : ℕ) :
    pairedDominationConst k = sSup {r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      @IsInPairedDomClass (Fin n) _ G (Classical.decRel G.Adj) k ∧
      r = (G.pairedDominationNumber : ℝ) / (n : ℝ)} := by rfl

private lemma connected_top_fin {n : ℕ} (hn : 1 ≤ n) : (⊤ : SimpleGraph (Fin n)).Connected :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ⟨fun x y ↦ if h : x = y then h ▸ Reachable.refl x else Adj.reachable h⟩

private lemma pairedDomRatioSet_nonempty {k : ℕ} (hk : 1 ≤ k) :
    {r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      @IsInPairedDomClass (Fin n) _ G (Classical.decRel G.Adj) k ∧
      r = (G.pairedDominationNumber : ℝ) / (n : ℝ)}.Nonempty := by
  classical
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨_, ⟨3, ⊤, ?_, rfl⟩⟩
    rw [isInPairedDomClass_congr_decidable _ _ inferInstance, isInPairedDomClass_one_iff]
    exact ⟨connected_top_fin (by omega), by simp⟩
  · refine ⟨_, ⟨k + 1, ⊤, ?_, rfl⟩⟩
    rw [isInPairedDomClass_congr_decidable _ _ inferInstance, isInPairedDomClass_iff_of_two_le hk2]
    exact ⟨connected_top_fin (by omega), by simp⟩

private lemma pos_cast_of_connected_fin {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.Connected) :
    0 < (n : ℝ) :=
  have : Nonempty (Fin n) := h.nonempty
  Nat.cast_pos.mpr (Fintype.card_pos.trans_eq (Fintype.card_fin n))

private lemma pairedDomRatioSet_bddAbove (k : ℕ) :
    BddAbove {r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      @IsInPairedDomClass (Fin n) _ G (Classical.decRel G.Adj) k ∧
      r = (G.pairedDominationNumber : ℝ) / (n : ℝ)} := by
  refine ⟨1, ?_⟩; rintro _ ⟨n, G, hG, rfl⟩
  rw [div_le_one (pos_cast_of_connected_fin hG.1)]
  exact_mod_cast G.pairedDominationNumber_le_card.trans_eq (Fintype.card_fin n)

/-- Universal upper-bound characterization of `pairedDominationConst k` ($k \ge 1$). -/
theorem pairedDominationConst_le_iff {k : ℕ} (hk : 1 ≤ k) {c : ℝ} :
    pairedDominationConst k ≤ c ↔ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsInPairedDomClass k → (G.pairedDominationNumber : ℝ) ≤ c * (n : ℝ) := by
  rw [pairedDominationConst_def, csSup_le_iff (pairedDomRatioSet_bddAbove k)
    (pairedDomRatioSet_nonempty hk)]
  refine ⟨fun h n G _ hG ↦ (div_le_iff₀ (pos_cast_of_connected_fin hG.1)).mp
    (h ((G.pairedDominationNumber : ℝ) / (n : ℝ))
      ⟨n, G, (isInPairedDomClass_congr_decidable G _ _ k).mp hG, rfl⟩), ?_⟩
  rintro h _ ⟨n, G, hG, rfl⟩
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  exact (div_le_iff₀ (pos_cast_of_connected_fin hG.1)).mpr (h n G hG)

/-- Nonnegativity of `pairedDominationConst k` for `1 ≤ k`. -/
theorem pairedDominationConst_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ pairedDominationConst k := by
  obtain ⟨_, n, G, hG, rfl⟩ := pairedDomRatioSet_nonempty hk
  exact (by positivity : 0 ≤ (G.pairedDominationNumber : ℝ) / (n : ℝ)).trans
    (le_csSup (pairedDomRatioSet_bddAbove k) ⟨n, G, hG, rfl⟩)

/-- Upper bound `pairedDominationConst k ≤ 1` for `1 ≤ k`. -/
theorem pairedDominationConst_le_one {k : ℕ} (hk : 1 ≤ k) : pairedDominationConst k ≤ 1 := by
  rw [pairedDominationConst_le_iff hk]; intro n G _ _; rw [one_mul]
  exact_mod_cast G.pairedDominationNumber_le_card.trans_eq (Fintype.card_fin n)

private def equivComapIso {α β : Type*} (G : SimpleGraph α) (e : α ≃ β) :
    G ≃g G.comap e.symm where
  toEquiv := e
  map_rel_iff' := by simp

/-- Universe-polymorphic multiplicative bound from `pairedDominationConst k` ($k \ge 1$). -/
theorem pairedDominationNumber_le_pairedDominationConst_mul_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hG : G.IsInPairedDomClass k) :
    (G.pairedDominationNumber : ℝ) ≤ pairedDominationConst k * (Fintype.card V : ℝ) := by
  classical
  let iso := equivComapIso G (Fintype.equivFin V)
  have hbound := (pairedDominationConst_le_iff hk).mp le_rfl (Fintype.card V) _
    (iso.isInPairedDomClass_iff.mp hG)
  rwa [← iso.pairedDominationNumber_eq] at hbound

/-- Universe-polymorphic ratio bound for any finite `G` in $\mathcal{G}_k$ ($k \ge 1$). -/
theorem div_card_le_pairedDominationConst {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hG : G.IsInPairedDomClass k) :
    (G.pairedDominationNumber : ℝ) / (Fintype.card V : ℝ) ≤ pairedDominationConst k :=
  have : Nonempty V := hG.1.nonempty
  (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    (pairedDominationNumber_le_pairedDominationConst_mul_card hk hG)

/-- Universe-polymorphic introduction rule for `pairedDominationConst k ≤ c` ($k \ge 1$). -/
theorem pairedDominationConst_le_of_forall {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (h : ∀ (U : Type u) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj],
      G.IsInPairedDomClass k → (G.pairedDominationNumber : ℝ) ≤ c * (Fintype.card U : ℝ)) :
    pairedDominationConst k ≤ c := by
  rw [pairedDominationConst_le_iff hk]; intro n G _ hG; classical
  let iso := equivComapIso G (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n))
  have hbound := h (ULift.{u} (Fin n)) _ (iso.isInPairedDomClass_iff.mp hG)
  rwa [← iso.pairedDominationNumber_eq, Fintype.card_ulift, Fintype.card_fin] at hbound

/-- Object-wise bound $\gamma_{\mathrm{pr}}(G) \le \frac{4}{7}|V|$. -/
def PairedDomFourSeventhFor {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  (G.pairedDominationNumber : ℝ) ≤ (4 / 7 : ℝ) * (Fintype.card V : ℝ)

/-- Definitional expansion of `SimpleGraph.PairedDomFourSeventhFor`. -/
theorem pairedDomFourSeventhFor_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.PairedDomFourSeventhFor =
      ((G.pairedDominationNumber : ℝ) ≤ (4 / 7 : ℝ) * (Fintype.card V : ℝ)) := by rfl

/-- Logical characterization of `SimpleGraph.PairedDomFourSeventhFor`. -/
@[simp, grind =]
theorem pairedDomFourSeventhFor_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.PairedDomFourSeventhFor ↔
      (G.pairedDominationNumber : ℝ) ≤ (4 / 7 : ℝ) * (Fintype.card V : ℝ) := by rfl

/-- Natural-number cleared-denominator equivalence `7 * G.pairedDominationNumber ≤ 4 * |V|`. -/
theorem pairedDomFourSeventhFor_iff_mul_le {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.PairedDomFourSeventhFor ↔ 7 * G.pairedDominationNumber ≤ 4 * Fintype.card V := by
  rw [pairedDomFourSeventhFor_iff]
  refine ⟨fun h ↦ Nat.cast_le (α := ℝ).mp (by push_cast; linarith),
    fun h ↦ by have h' : ((7 * G.pairedDominationNumber : ℕ) : ℝ) ≤ (4 * Fintype.card V : ℕ) :=
      Nat.cast_le.mpr h; push_cast at h'; linarith⟩

/-- Equivalent `(10 / 17 - 2 / 119)` difference form of `PairedDomFourSeventhFor`. -/
theorem pairedDomFourSeventhFor_iff_sub {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.PairedDomFourSeventhFor ↔
      (G.pairedDominationNumber : ℝ) ≤ (10 / 17 - 2 / 119 : ℝ) * (Fintype.card V : ℝ) := by
  rw [pairedDomFourSeventhFor_iff]; norm_num

/-- **Minimum-degree-$4$ paired domination conjecture** (Cs. Bujtás and M. A. Henning, *Paired
domination in graphs with minimum degree four*, Discrete Math. (2026), Paper No. 114923,
motivated by X. G. Chen, L. Sun, and H. M. Xing (2007) and W. Goddard and M. A. Henning (2009)):
every finite simple graph `G` with `4 ≤ G.minDegree` satisfies
`(G.pairedDominationNumber : ℝ) ≤ (4 / 7 : ℝ) * (Fintype.card V : ℝ)`. -/
def PairedDomMinDegreeFourConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ G.minDegree → G.PairedDomFourSeventhFor

/-- Definitional expansion of `SimpleGraph.PairedDomMinDegreeFourConjecture`. -/
theorem pairedDomMinDegreeFourConjecture_def :
    PairedDomMinDegreeFourConjecture = (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      4 ≤ G.minDegree → G.PairedDomFourSeventhFor) := by rfl

/-- Logical characterization of `SimpleGraph.PairedDomMinDegreeFourConjecture`. -/
@[simp, grind =]
theorem pairedDomMinDegreeFourConjecture_iff :
    PairedDomMinDegreeFourConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        4 ≤ G.minDegree → G.PairedDomFourSeventhFor := by rfl

/-- Universe-polymorphic elimination rule for `PairedDomMinDegreeFourConjecture`. -/
theorem PairedDomMinDegreeFourConjecture.bound (h : PairedDomMinDegreeFourConjecture) {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 4 ≤ G.minDegree) :
    G.PairedDomFourSeventhFor := by
  classical
  let iso := equivComapIso G (Fintype.equivFin V)
  have hfin := h (Fintype.card V) _ ((iso_minDegree_eq iso) ▸ hδ)
  rwa [pairedDomFourSeventhFor_iff, Fintype.card_fin, ← iso.pairedDominationNumber_eq] at hfin

/-- Universe-polymorphic characterization of `PairedDomMinDegreeFourConjecture`. -/
theorem pairedDomMinDegreeFourConjecture_iff_forall :
    PairedDomMinDegreeFourConjecture ↔
      ∀ (U : Type u) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj],
        4 ≤ G.minDegree → G.PairedDomFourSeventhFor := by
  refine ⟨fun h U _ G _ hδ ↦ h.bound G hδ, fun h n G _ hδ ↦ ?_⟩; classical
  let iso := equivComapIso G (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n))
  have hu := h (ULift.{u} (Fin n)) _ ((iso_minDegree_eq iso) ▸ hδ)
  rwa [pairedDomFourSeventhFor_iff, Fintype.card_ulift, ← iso.pairedDominationNumber_eq] at hu

/-- `PairedDomMinDegreeFourConjecture` implies `pairedDominationConst 4 ≤ 4 / 7`. -/
theorem PairedDomMinDegreeFourConjecture.pairedDominationConst_four_le
    (h : PairedDomMinDegreeFourConjecture) : pairedDominationConst 4 ≤ 4 / 7 := by
  rw [pairedDominationConst_le_iff (by omega)]
  intro n G _ hG; simpa [Fintype.card_fin] using h n G hG.2.1

/-- Object-wise bound $\gamma_{\mathrm{pr}}(G) \le \frac{1}{2}|V|$. -/
def PairedDomHalfFor {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  (G.pairedDominationNumber : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ)

/-- Definitional expansion of `SimpleGraph.PairedDomHalfFor`. -/
theorem pairedDomHalfFor_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.PairedDomHalfFor =
      ((G.pairedDominationNumber : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ)) := by rfl

/-- Logical characterization of `SimpleGraph.PairedDomHalfFor`. -/
@[simp, grind =]
theorem pairedDomHalfFor_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.PairedDomHalfFor ↔
      (G.pairedDominationNumber : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ) := by rfl

/-- Natural-number cleared-denominator equivalence `2 * G.pairedDominationNumber ≤ |V|`. -/
theorem pairedDomHalfFor_iff_mul_le {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.PairedDomHalfFor ↔ 2 * G.pairedDominationNumber ≤ Fintype.card V := by
  rw [pairedDomHalfFor_iff]
  refine ⟨fun h ↦ Nat.cast_le (α := ℝ).mp (by push_cast; linarith),
    fun h ↦ by have h' : ((2 * G.pairedDominationNumber : ℕ) : ℝ) ≤ Fintype.card V :=
      Nat.cast_le.mpr h; push_cast at h'; linarith⟩

/-- **Bipartite $4$-regular paired domination conjecture** (motivated by W. J. Desormeaux and
M. A. Henning, *Paired domination in graphs: a survey and recent results*, Util. Math. **94**
(2014), 101–166, and posed for $4$-regular graphs by Cs. Bujtás and M. A. Henning, Discrete Math.
(2026), Paper No. 114923): every finite bipartite $4$-regular simple graph `G` satisfies
`(G.pairedDominationNumber : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ)`. -/
def BipartiteFourRegularPairedDomConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsBipartite → G.IsRegularOfDegree 4 → G.PairedDomHalfFor

/-- Definitional expansion of `SimpleGraph.BipartiteFourRegularPairedDomConjecture`. -/
theorem bipartiteFourRegularPairedDomConjecture_def :
    BipartiteFourRegularPairedDomConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsBipartite → G.IsRegularOfDegree 4 → G.PairedDomHalfFor) := by rfl

/-- Logical characterization of `SimpleGraph.BipartiteFourRegularPairedDomConjecture`. -/
@[simp, grind =]
theorem bipartiteFourRegularPairedDomConjecture_iff :
    BipartiteFourRegularPairedDomConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsBipartite → G.IsRegularOfDegree 4 → G.PairedDomHalfFor := by rfl

private lemma iso_isBipartite {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.IsBipartite) : H.IsBipartite :=
  let ⟨c⟩ := hG; ⟨c.comp e.symm.toHom⟩

private lemma iso_isRegularOfDegree {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {d : ℕ}
    (hG : G.IsRegularOfDegree d) : H.IsRegularOfDegree d := fun w ↦ by
  have hdeg : G.degree (e.symm w) = H.degree w := by simp
  exact hdeg.symm.trans (hG (e.symm w))

/-- Universe-polymorphic elimination rule for `BipartiteFourRegularPairedDomConjecture`. -/
theorem BipartiteFourRegularPairedDomConjecture.bound (h : BipartiteFourRegularPairedDomConjecture)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    (hreg : G.IsRegularOfDegree 4) : G.PairedDomHalfFor := by
  classical
  let iso := equivComapIso G (Fintype.equivFin V)
  have hfin := h (Fintype.card V) _ (iso_isBipartite iso hbip) (iso_isRegularOfDegree iso hreg)
  rwa [pairedDomHalfFor_iff, Fintype.card_fin, ← iso.pairedDominationNumber_eq] at hfin

/-- Universe-polymorphic characterization of `BipartiteFourRegularPairedDomConjecture`. -/
theorem bipartiteFourRegularPairedDomConjecture_iff_forall :
    BipartiteFourRegularPairedDomConjecture ↔
      ∀ (U : Type u) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj],
        G.IsBipartite → G.IsRegularOfDegree 4 → G.PairedDomHalfFor := by
  refine ⟨fun h U _ G _ hbip hreg ↦ h.bound G hbip hreg, fun h n G _ hbip hreg ↦ ?_⟩; classical
  let iso := equivComapIso G (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n))
  have hu := h (ULift.{u} (Fin n)) _ (iso_isBipartite iso hbip) (iso_isRegularOfDegree iso hreg)
  rwa [pairedDomHalfFor_iff, Fintype.card_ulift, ← iso.pairedDominationNumber_eq] at hu

/-! ### 4. Benchmark and Sharpness Witnesses Under Standard Lean Axioms ($K_{4,4}$ and Petersen) -/

/-- $K_{4,4}$ (`completeBipartiteGraph (Fin 4) (Fin 4)`) is $4$-regular. -/
theorem isRegularOfDegree_completeBipartiteGraph_fin_four
    (hdec : DecidableRel (completeBipartiteGraph (Fin 4) (Fin 4)).Adj) :
    let _ := hdec
    (completeBipartiteGraph (Fin 4) (Fin 4)).IsRegularOfDegree 4 := by
  intro _
  let _ := hdec
  rintro (i | j)
  · have hns : (completeBipartiteGraph (Fin 4) (Fin 4)).neighborFinset (.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext y; rcases y with a | b <;> simp [mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, hns, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hns : (completeBipartiteGraph (Fin 4) (Fin 4)).neighborFinset (.inr j) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext y; rcases y with a | b <;> simp [mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, hns, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- $K_{4,4}$ has paired domination number `2`. -/
theorem pairedDominationNumber_completeBipartiteGraph_fin_four :
    (completeBipartiteGraph (Fin 4) (Fin 4)).pairedDominationNumber = 2 :=
  pairedDominationNumber_completeBipartiteGraph

/-- Unconditional verification of `BipartiteFourRegularPairedDomConjecture` on $K_{4,4}$. -/
theorem pairedDomHalfFor_completeBipartiteGraph_fin_four :
    (completeBipartiteGraph (Fin 4) (Fin 4)).IsBipartite ∧
      (completeBipartiteGraph (Fin 4) (Fin 4)).pairedDominationNumber = 2 ∧
      (completeBipartiteGraph (Fin 4) (Fin 4)).PairedDomHalfFor :=
  ⟨IsBipartite.completeBipartiteGraph (Fin 4) (Fin 4),
    pairedDominationNumber_completeBipartiteGraph_fin_four,
    by rw [pairedDomHalfFor_iff_mul_le, pairedDominationNumber_completeBipartiteGraph]; simp⟩

/-- Unconditional verification of `PairedDomMinDegreeFourConjecture` on $K_{4,4}$. -/
theorem pairedDomFourSeventhFor_completeBipartiteGraph_fin_four :
    (completeBipartiteGraph (Fin 4) (Fin 4)).PairedDomFourSeventhFor := by
  rw [pairedDomFourSeventhFor_iff_mul_le, pairedDominationNumber_completeBipartiteGraph]; simp

/-- The $3$-regular Petersen graph has minimum degree `3`. -/
theorem minDegree_petersenGraph : petersenGraph.minDegree = 3 :=
  isRegularOfDegree_petersenGraph.minDegree_eq

private def petersenShift (k : Fin 5) : petersenGraph ≃g petersenGraph where
  toFun x := (x.1 + k, x.2)
  invFun x := (x.1 - k, x.2)
  left_inv x := Prod.ext (add_sub_cancel_right x.1 k) rfl
  right_inv x := Prod.ext (sub_add_cancel x.1 k) rfl
  map_rel_iff' := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩; cases b₁ <;> cases b₂ <;>
      simp [Equiv.coe_fn_mk, petersenGraph_adj, add_right_comm _ k, add_left_inj]

private def petersenEdgeRep : Fin 3 → (Fin 5 × Bool) × (Fin 5 × Bool)
  | 0 => ((0, false), (1, false))
  | 1 => ((0, true), (2, true))
  | 2 => ((0, false), (0, true))

private def petersenEdgeAll (p : Fin 5 × Fin 3) : (Fin 5 × Bool) × (Fin 5 × Bool) :=
  (petersenShift p.1 (petersenEdgeRep p.2).1, petersenShift p.1 (petersenEdgeRep p.2).2)

private lemma exists_petersenEdgeAll_of_adj {u v : Fin 5 × Bool} (h : petersenGraph.Adj u v) :
    ∃ p : Fin 5 × Fin 3,
      ({u, v} : Set (Fin 5 × Bool)) = {(petersenEdgeAll p).1, (petersenEdgeAll p).2} := by
  rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩; cases b₁ <;> cases b₂
  · rcases (petersenGraph_adj (i, false) (j, false)).mp h with rfl | rfl
    · exact ⟨(i, 0), by simp [petersenEdgeAll, petersenEdgeRep, petersenShift, add_comm]⟩
    · exact ⟨(j, 0), by
        simp [petersenEdgeAll, petersenEdgeRep, petersenShift, add_comm, Set.pair_comm]⟩
  · obtain rfl : i = j := (petersenGraph_adj (i, false) (j, true)).mp h
    exact ⟨(i, 2), by simp [petersenEdgeAll, petersenEdgeRep, petersenShift]⟩
  · obtain rfl : i = j := (petersenGraph_adj (i, true) (j, false)).mp h
    exact ⟨(i, 2), by simp [petersenEdgeAll, petersenEdgeRep, petersenShift, Set.pair_comm]⟩
  · rcases (petersenGraph_adj (i, true) (j, true)).mp h with rfl | rfl
    · exact ⟨(i, 1), by simp [petersenEdgeAll, petersenEdgeRep, petersenShift, add_comm]⟩
    · exact ⟨(j, 1), by
        simp [petersenEdgeAll, petersenEdgeRep, petersenShift, add_comm, Set.pair_comm]⟩

private lemma not_dominating_two_edges_petersen (t₁ : Fin 3) (p₂ : Fin 5 × Fin 3) :
    ∃ w : Fin 5 × Bool,
      let a := (petersenEdgeRep t₁).1; let b := (petersenEdgeRep t₁).2
      let c := (petersenEdgeAll p₂).1; let d := (petersenEdgeAll p₂).2
      w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ ¬ petersenGraph.Adj w a ∧ ¬ petersenGraph.Adj w b ∧
        ¬ petersenGraph.Adj w c ∧ ¬ petersenGraph.Adj w d := by
  rcases p₂ with ⟨i₂, t₂⟩; fin_cases t₁ <;> fin_cases i₂ <;> fin_cases t₂ <;> decide

/-- The paired domination number of the Petersen graph is `6` ($\frac{3}{5}$ of its order `10`). -/
theorem pairedDominationNumber_petersenGraph : petersenGraph.pairedDominationNumber = 6 := by
  have hnoIso : ∀ x : Fin 5 × Bool, ¬ petersenGraph.IsIsolated x := fun x ↦
    (petersenGraph.degree_pos x).mp (by rw [isRegularOfDegree_petersenGraph x]; omega)
  refine le_antisymm ?_ ?_
  · have hspoke : ∀ i : Fin 5, ∃ M : (petersenGraph.induce
        (({(i, false), (i, true)} : Finset (Fin 5 × Bool)) : Set _)).Subgraph,
        M.IsPerfectMatching := fun i ↦ by
      rw [Finset.coe_pair, exists_isPerfectMatching_induce_pair_iff]; fin_cases i <;> decide
    let S : Finset (Fin 5 × Bool) := ({(0, false), (0, true)} ∪ {(1, false), (1, true)}) ∪
      {(2, false), (2, true)}
    have hMS := exists_isPerfectMatching_induce_coe_union (by decide)
      (exists_isPerfectMatching_induce_coe_union (by decide) (hspoke 0) (hspoke 1)) (hspoke 2)
    have hdom : petersenGraph.IsDominatingSet (S : Set (Fin 5 × Bool)) := by
      rw [isDominatingSet_iff]
      exact (by decide : ∀ u : Fin 5 × Bool, u ∈ S ∨ ∃ v ∈ S, petersenGraph.Adj u v)
    exact (pairedDominationNumber_le_of_isPairedDominatingSet ⟨hdom, hMS⟩).trans_eq (by decide)
  · by_contra! hlt
    obtain ⟨S, hS, hcard⟩ := exists_isPairedDominatingSet_card_eq_pairedDominationNumber hnoIso
    have h2 : 2 ≤ S.card := hcard ▸ two_le_pairedDominationNumber_of_nonempty hnoIso
    obtain ⟨m, hm⟩ := hS.even_card
    obtain ⟨hdom, μ, hμ⟩ := isPairedDominatingSet_iff_exists_isOneFactor.mp hS
    have hex_two_edges : ∃ a b c d : Fin 5 × Bool, petersenGraph.Adj a b ∧
        petersenGraph.Adj c d ∧ (S : Set (Fin 5 × Bool)) = {a, b} ∪ {c, d} := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let b : Fin 5 × Bool := (μ ⟨a, ha⟩).1
      have hadj₁ : petersenGraph.Adj a b := hμ.adj ⟨a, ha⟩
      rcases (by omega : S.card = 2 ∨ S.card = 4) with hc2 | hc4
      · have hsub : ({a, b} : Finset _) = S := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr (μ ⟨a, ha⟩).2⟩)
          (by rw [Finset.card_pair hadj₁.ne, hc2])
        exact ⟨a, b, a, b, hadj₁, hadj₁, by rw [← hsub, Set.union_self, Finset.coe_pair]⟩
      · obtain ⟨c, hcS, hcab⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := ({a, b} : Finset _)) (t := S) (by rw [Finset.card_pair hadj₁.ne, hc4]; omega)
        let d : Fin 5 × Bool := (μ ⟨c, hcS⟩).1
        have hadj₂ : petersenGraph.Adj c d := hμ.adj ⟨c, hcS⟩
        have hdab : d ∉ ({a, b} : Finset _) := fun hd ↦ (Finset.mem_insert.mp hd).elim
          (fun hda ↦ hcab (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
            (congrArg Subtype.val ((hμ.apply_apply ⟨c, hcS⟩).symm.trans
              (congrArg μ (Subtype.ext hda))))))))
          (fun hdb' ↦ hcab (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val
            ((hμ.apply_apply ⟨c, hcS⟩).symm.trans
              ((congrArg μ (Subtype.ext (Finset.mem_singleton.mp hdb'))).trans
                (hμ.apply_apply ⟨a, ha⟩)))))))
        have hdisj : Disjoint ({a, b} : Finset _) {c, d} := Finset.disjoint_right.mpr fun x hx ↦
          (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hcab)
            (fun h ↦ Finset.mem_singleton.mp h ▸ hdab)
        have hTS : ({a, b} ∪ {c, d} : Finset _) = S := Finset.eq_of_subset_of_card_le
          (Finset.union_subset_iff.mpr
            ⟨Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr (μ ⟨a, ha⟩).2⟩,
             Finset.insert_subset_iff.mpr ⟨hcS, Finset.singleton_subset_iff.mpr (μ ⟨c, hcS⟩).2⟩⟩)
          (by rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hadj₁.ne,
            Finset.card_pair hadj₂.ne, hc4])
        exact ⟨a, b, c, d, hadj₁, hadj₂, by
          rw [← hTS, Finset.coe_union, Finset.coe_pair, Finset.coe_pair]⟩
    obtain ⟨a, b, c, d, hadj₁, hadj₂, hS_eq⟩ := hex_two_edges
    obtain ⟨⟨i₁, t₁⟩, hrep₁⟩ := exists_petersenEdgeAll_of_adj hadj₁
    let σ := petersenShift (-i₁)
    have hdom' := (σ.isDominatingSet_image_iff _).mpr hdom
    have himg₁ : σ '' ({a, b} : Set (Fin 5 × Bool)) =
        {(petersenEdgeRep t₁).1, (petersenEdgeRep t₁).2} := by
      rw [hrep₁]; ext; simp [σ, petersenEdgeAll, petersenShift]
    obtain ⟨p₂, hrep₂⟩ := exists_petersenEdgeAll_of_adj (σ.map_adj_iff.mpr hadj₂)
    have himgS : σ '' (S : Set (Fin 5 × Bool)) =
        {(petersenEdgeRep t₁).1, (petersenEdgeRep t₁).2} ∪
          {(petersenEdgeAll p₂).1, (petersenEdgeAll p₂).2} := by
      rw [hS_eq, Set.image_union, himg₁, Set.image_pair, hrep₂]
    rw [himgS] at hdom'
    obtain ⟨w, hwa, hwb, hwc, hwd, hnwa, hnwb, hnwc, hnwd⟩ :=
      not_dominating_two_edges_petersen t₁ p₂
    obtain ⟨_, (rfl | rfl) | (rfl | rfl), hadjz⟩ :=
      (isDominatingSet_iff.mp hdom' w).resolve_left (by simp [hwa, hwb, hwc, hwd])
    · exact hnwa hadjz
    · exact hnwb hadjz
    · exact hnwc hadjz
    · exact hnwd hadjz

/-- Sharpness witness for `PairedDomMinDegreeFourConjecture`: the $3$-regular Petersen graph
(`minDegree = 3`) fails `PairedDomFourSeventhFor`. -/
theorem not_pairedDomFourSeventhFor_petersenGraph : ¬ petersenGraph.PairedDomFourSeventhFor := by
  rw [pairedDomFourSeventhFor_iff_mul_le, pairedDominationNumber_petersenGraph]; simp

end AsymptoticConstAndConjectures

end SimpleGraph
