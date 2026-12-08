module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import PaperLib.Combinatorics.GraphMinor.TreeAttachment
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Separation Triples, Nice Tree Decompositions, Below-Bag Separators, and Kloks's Theorem

Theory (under standard Lean axioms) of $k$-separation triples (`SimpleGraph.IsSeparationTriple`),
treewidth
restriction/extension helpers, nice tree decompositions (Kloks's canonical orientation), below-bag
separator sets (`SimpleGraph.belowBagSet`), the unconditional Kloks Nice Tree Decomposition Theorem
on `Fin n` (including `IsEmpty V` and `k = 0`), and concrete nontrivial witnesses.

## Main declarations

* `IsSeparationTriple`, `isSeparationTriple_def`, `isSeparationTriple_iff`,
  `isSeparationTriple_iff_of_finite`, `IsSeparationTriple.symm`, `IsSeparationTriple.mono`,
  `IsSeparationTriple.anti`, `Iso.isSeparationTriple_image_iff`, `IsSeparationTriple.isSeparation`,
  `IsSeparation.isSeparationTriple`, `isSeparationTriple_iff_isSeparation`
* `IsTreeDecomposition.induce`, `IsTreeDecompositionOfWidthLe.induce`, `HasTreewidthLe.induce`,
  `treewidth_induce_le`, `IsTreeDecomposition.ofInduceCompl`,
  `IsTreeDecompositionOfWidthLe.ofInduceCompl`, `treewidth_le_treewidth_induce_compl_add_ncard`,
  `treewidth_eq_zero_of_subsingleton`, `treewidth_induce_univ`,
  `exists_isTreeDecompositionOfWidthLe_treewidth`
* `IsTree.sector_eq_bridgeReachSet_of_isChild`, `IsBaseNode`, `IsIntroduceNode`, `IsForgetNode`,
  `IsJoinNode`, `IsNiceTreeDecomposition`, `IsNiceTreeDecomposition.comap_treeIso`,
  `IsNiceTreeDecomposition.ncard_neighborSet_le_three`, `IsNiceTreeDecomposition.degree_le_three`
* `belowBagSet`, `belowBagSet_def`, `mem_belowBagSet_iff`,
  `IsTreeDecomposition.belowBagSet_root_of_bag_eq_empty`,
  `IsTreeDecomposition.belowBagSet_mono_of_isAncestor`,
  `IsTreeDecomposition.belowBagSet_mono_of_isChild`, `IsBaseNode.belowBagSet_eq_empty`,
  `IsIntroduceNode.belowBagSet_eq`, `IsForgetNode.belowBagSet_eq_insert`,
  `IsJoinNode.belowBagSet_eq_union`, `IsJoinNode.disjoint_belowBagSet`,
  `IsJoinNode.not_adj_belowBagSet`, `IsTreeDecomposition.isSeparationTriple_belowBagSet`
* `IsTreeDecompositionOfWidthLe.exists_isNice`, `HasTreewidthLe.exists_isNice`,
  `exists_isNice_treewidth`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. $k$-Separation Triples (`SimpleGraph.IsSeparationTriple`) -/
section SeparationTriple
variable {V W : Type*} {G G₁ G₂ : SimpleGraph V} {H : SimpleGraph W}
  {k m : ℕ} {V₁ S V₂ : Set V}

/-- `(V₁, S, V₂)` is a *$k$-separation triple* of `G` if `S` is finite with `S.ncard ≤ k`,
`{V₁, S, V₂}` partitions `Set.univ`, and no edge of `G` joins `V₁` to `V₂`. -/
def IsSeparationTriple (G : SimpleGraph V) (k : ℕ) (V₁ S V₂ : Set V) : Prop :=
  S.Finite ∧ S.ncard ≤ k ∧ Disjoint V₁ S ∧ Disjoint V₁ V₂ ∧ Disjoint S V₂ ∧
    V₁ ∪ S ∪ V₂ = Set.univ ∧ ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬ G.Adj u v

lemma isSeparationTriple_def (G : SimpleGraph V) (k : ℕ) (V₁ S V₂ : Set V) :
    G.IsSeparationTriple k V₁ S V₂ = (S.Finite ∧ S.ncard ≤ k ∧ Disjoint V₁ S ∧
      Disjoint V₁ V₂ ∧ Disjoint S V₂ ∧ V₁ ∪ S ∪ V₂ = Set.univ ∧
      ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬ G.Adj u v) := rfl

@[simp, grind =] lemma isSeparationTriple_iff :
    G.IsSeparationTriple k V₁ S V₂ ↔ S.Finite ∧ S.ncard ≤ k ∧ Disjoint V₁ S ∧
      Disjoint V₁ V₂ ∧ Disjoint S V₂ ∧ V₁ ∪ S ∪ V₂ = Set.univ ∧
      ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬ G.Adj u v := Iff.rfl

/-- On a finite vertex type, the finiteness conjunct of `IsSeparationTriple` is automatic. -/
theorem isSeparationTriple_iff_of_finite [Finite V] :
    G.IsSeparationTriple k V₁ S V₂ ↔ S.ncard ≤ k ∧ Disjoint V₁ S ∧
      Disjoint V₁ V₂ ∧ Disjoint S V₂ ∧ V₁ ∪ S ∪ V₂ = Set.univ ∧
      ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬ G.Adj u v := by simp [Set.toFinite S]

theorem IsSeparationTriple.finite_sep (h : G.IsSeparationTriple k V₁ S V₂) : S.Finite := h.1

theorem IsSeparationTriple.ncard_le (h : G.IsSeparationTriple k V₁ S V₂) : S.ncard ≤ k := h.2.1

theorem IsSeparationTriple.disjoint_left_sep (h : G.IsSeparationTriple k V₁ S V₂) :
    Disjoint V₁ S := h.2.2.1

theorem IsSeparationTriple.disjoint_left_right (h : G.IsSeparationTriple k V₁ S V₂) :
    Disjoint V₁ V₂ := h.2.2.2.1

theorem IsSeparationTriple.disjoint_sep_right (h : G.IsSeparationTriple k V₁ S V₂) :
    Disjoint S V₂ := h.2.2.2.2.1

theorem IsSeparationTriple.union_eq_univ (h : G.IsSeparationTriple k V₁ S V₂) :
    V₁ ∪ S ∪ V₂ = Set.univ := h.2.2.2.2.2.1

theorem IsSeparationTriple.not_adj (h : G.IsSeparationTriple k V₁ S V₂) {u v : V}
    (hu : u ∈ V₁) (hv : v ∈ V₂) : ¬ G.Adj u v := h.2.2.2.2.2.2 hu hv

/-- Symmetry of a separation triple: swapping `V₁` and `V₂` preserves `IsSeparationTriple`. -/
theorem IsSeparationTriple.symm (h : G.IsSeparationTriple k V₁ S V₂) :
    G.IsSeparationTriple k V₂ S V₁ :=
  ⟨h.finite_sep, h.ncard_le, h.disjoint_sep_right.symm, h.disjoint_left_right.symm,
    h.disjoint_left_sep.symm, by rw [← h.union_eq_univ]; ext x; simp only [Set.mem_union]; tauto,
    fun _ _ hu hv hadj ↦ h.not_adj hv hu hadj.symm⟩

/-- Width monotonicity of `SimpleGraph.IsSeparationTriple`. -/
theorem IsSeparationTriple.mono (h : G.IsSeparationTriple k V₁ S V₂) (hkm : k ≤ m) :
    G.IsSeparationTriple m V₁ S V₂ :=
  ⟨h.finite_sep, h.ncard_le.trans hkm, h.disjoint_left_sep, h.disjoint_left_right,
    h.disjoint_sep_right, h.union_eq_univ, fun _ _ hu hv ↦ h.not_adj hu hv⟩

/-- Spanning-subgraph antitonicity: if `G₁ ≤ G₂`, every separation triple of `G₂` is one of `G₁`. -/
theorem IsSeparationTriple.anti (hle : G₁ ≤ G₂) (h : G₂.IsSeparationTriple k V₁ S V₂) :
    G₁.IsSeparationTriple k V₁ S V₂ :=
  ⟨h.finite_sep, h.ncard_le, h.disjoint_left_sep, h.disjoint_left_right,
    h.disjoint_sep_right, h.union_eq_univ, fun _ _ hu hv hadj ↦ h.not_adj hu hv (hle hadj)⟩

/-- Transport of a separation triple along a graph isomorphism `e : G ≃g H`. -/
theorem IsSeparationTriple.map_iso (h : G.IsSeparationTriple k V₁ S V₂) (e : G ≃g H) :
    H.IsSeparationTriple k (e '' V₁) (e '' S) (e '' V₂) :=
  ⟨h.finite_sep.image e, (Set.ncard_image_of_injective S e.injective).symm ▸ h.ncard_le,
    Set.disjoint_image_of_injective e.injective h.disjoint_left_sep,
    Set.disjoint_image_of_injective e.injective h.disjoint_left_right,
    Set.disjoint_image_of_injective e.injective h.disjoint_sep_right,
    by rw [← Set.image_union, ← Set.image_union, h.union_eq_univ, Set.image_univ,
      e.surjective.range_eq],
    fun _ _ ⟨_, hu, h1⟩ ⟨_, hv, h2⟩ hadj ↦ h.not_adj hu hv
      (e.map_rel_iff.mp (h1 ▸ h2 ▸ hadj))⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsSeparationTriple`. -/
theorem Iso.isSeparationTriple_image_iff (e : G ≃g H) :
    H.IsSeparationTriple k (e '' V₁) (e '' S) (e '' V₂) ↔ G.IsSeparationTriple k V₁ S V₂ :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.map_iso e.symm, fun h ↦ h.map_iso e⟩

/-- The overlap `(V₁ ∪ S) ∩ (V₂ ∪ S)` of the two sides of a separation triple equals `S`. -/
theorem IsSeparationTriple.union_inter_union_eq (h : G.IsSeparationTriple k V₁ S V₂) :
    (V₁ ∪ S) ∩ (V₂ ∪ S) = S := Set.ext fun _ ↦
  ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hx1 ↦ h2.elim
    (fun hx2 ↦ (Set.disjoint_left.mp h.disjoint_left_right hx1 hx2).elim) id) id,
    fun hx ↦ ⟨.inr hx, .inr hx⟩⟩

/-- Every $k$-separation triple `(V₁, S, V₂)` yields a separation `(V₁ ∪ S, V₂ ∪ S)` of `G`. -/
theorem IsSeparationTriple.isSeparation (h : G.IsSeparationTriple k V₁ S V₂) :
    G.IsSeparation (V₁ ∪ S) (V₂ ∪ S) :=
  ⟨by ext x; have hx := congrArg (x ∈ ·) h.union_eq_univ
      simp only [Set.mem_union, Set.mem_univ, iff_true] at hx ⊢; tauto,
    fun _ hu _ hv ↦ h.not_adj (hu.1.elim id fun hS ↦ (hu.2 (.inr hS)).elim)
      (hv.1.elim id fun hS ↦ (hv.2 (.inr hS)).elim)⟩

/-- Every separation `(A, B)` of `G` with finite separator `A ∩ B` of size `≤ k` yields a
$k$-separation triple `(A \ B, A ∩ B, B \ A)`. -/
theorem IsSeparation.isSeparationTriple {A B : Set V} (h : G.IsSeparation A B)
    (hfin : (A ∩ B).Finite) (hcard : (A ∩ B).ncard ≤ k) :
    G.IsSeparationTriple k (A \ B) (A ∩ B) (B \ A) :=
  ⟨hfin, hcard, Set.disjoint_left.mpr fun _ hx h2 ↦ hx.2 h2.2,
    Set.disjoint_left.mpr fun _ hx h2 ↦ hx.2 h2.1,
    Set.disjoint_left.mpr fun _ hx h2 ↦ h2.2 hx.1,
    by ext x; have hx := congrArg (x ∈ ·) h.1
       simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_univ, iff_true] at hx ⊢
       tauto,
    fun _ _ hu hv ↦ h.2 hu hv⟩

/-- Equivalence characterizing `IsSeparationTriple` via `CanonicalTree.IsSeparation`. -/
theorem isSeparationTriple_iff_isSeparation :
    G.IsSeparationTriple k V₁ S V₂ ↔
      S.Finite ∧ S.ncard ≤ k ∧ Disjoint V₁ S ∧ Disjoint V₁ V₂ ∧ Disjoint S V₂ ∧
        G.IsSeparation (V₁ ∪ S) (V₂ ∪ S) :=
  ⟨fun h ↦ ⟨h.finite_sep, h.ncard_le, h.disjoint_left_sep, h.disjoint_left_right,
      h.disjoint_sep_right, h.isSeparation⟩,
    fun ⟨hfin, hcard, d1, d2, d3, hsep⟩ ↦ ⟨hfin, hcard, d1, d2, d3,
      by ext x; have hx := congrArg (x ∈ ·) hsep.1
         simp only [Set.mem_union, Set.mem_univ, iff_true] at hx ⊢; tauto,
      fun _ _ hu hv ↦
        hsep.2 ⟨.inl hu, fun h ↦ h.elim (Set.disjoint_left.mp d2 hu) (Set.disjoint_left.mp d1 hu)⟩
          ⟨.inl hv, fun h ↦ h.elim (Set.disjoint_right.mp d2 hv) (Set.disjoint_right.mp d3 hv)⟩⟩⟩
end SeparationTriple

/-! ### 2. Tree Decomposition & Treewidth Helpers -/
section TreewidthHelpers
variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} {k : ℕ}

theorem IsTreeDecomposition.induce (h : G.IsTreeDecomposition T X) (s : Set V) :
    (G.induce s).IsTreeDecomposition T (fun t ↦ {x : s | x.1 ∈ X t}) :=
  ⟨h.isTree, by ext x; simpa using h.exists_mem_of_vertex x.1,
    fun _ _ hadj ↦ h.exists_bag_of_adj hadj, fun x ↦ h.preconnected_fiber x.1⟩

/-- Restricting a width-`≤ k` tree decomposition of `G` to `G.induce s`. -/
theorem IsTreeDecompositionOfWidthLe.induce (h : G.IsTreeDecompositionOfWidthLe T X k) (s : Set V) :
    (G.induce s).IsTreeDecompositionOfWidthLe T (fun t ↦ {x : s | x.1 ∈ X t}) k :=
  ⟨h.1.induce s, fun t ↦
    ⟨((h.2 t).1.subset (Set.image_subset_iff.mpr fun _ hx ↦ hx)).of_finite_image
        Subtype.val_injective.injOn,
      (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hx ↦ hx) Subtype.val_injective.injOn
        (h.2 t).1).trans (h.2 t).2⟩⟩

/-- Induced-subgraph monotonicity of `SimpleGraph.HasTreewidthLe`. -/
theorem HasTreewidthLe.induce (h : G.HasTreewidthLe k) (s : Set V) :
    (G.induce s).HasTreewidthLe k :=
  let ⟨n, T, X, hTD⟩ := h; ⟨n, T, fun t ↦ {x : s | x.1 ∈ X t}, hTD.induce s⟩

/-- Induced-subgraph monotonicity of `SimpleGraph.treewidth`. -/
theorem treewidth_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).treewidth ≤ G.treewidth :=
  treewidth_le_iff_hasTreewidthLe.mpr (G.hasTreewidthLe_treewidth.induce s)

/-- Extending a tree decomposition `(T, Y)` of `G.induce Sᶜ` to `G` by adding `S` to every bag. -/
theorem IsTreeDecomposition.ofInduceCompl {S : Set V} {Y : I → Set (Sᶜ : Set V)}
    (h : (G.induce Sᶜ).IsTreeDecomposition T Y) :
    G.IsTreeDecomposition T (fun t ↦ S ∪ Subtype.val '' Y t) := by
  obtain ⟨t₀⟩ := h.isTree.connected.nonempty
  refine ⟨h.isTree, ?_, fun u v hadj ↦ ?_, fun v ↦ ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
    by_cases hv : v ∈ S
    · exact ⟨t₀, .inl hv⟩
    · obtain ⟨t, ht⟩ := h.exists_mem_of_vertex ⟨v, hv⟩; exact ⟨t, .inr ⟨⟨v, hv⟩, ht, rfl⟩⟩
  · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact ⟨t₀, .inl hu, .inl hv⟩
    · obtain ⟨t, ht⟩ := h.exists_mem_of_vertex ⟨v, hv⟩
      exact ⟨t, .inl hu, .inr ⟨⟨v, hv⟩, ht, rfl⟩⟩
    · obtain ⟨t, ht⟩ := h.exists_mem_of_vertex ⟨u, hu⟩
      exact ⟨t, .inr ⟨⟨u, hu⟩, ht, rfl⟩, .inl hv⟩
    · obtain ⟨t, hut, hvt⟩ := h.exists_bag_of_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hadj
      exact ⟨t, .inr ⟨⟨u, hu⟩, hut, rfl⟩, .inr ⟨⟨v, hv⟩, hvt, rfl⟩⟩
  · by_cases hv : v ∈ S
    · have huniv : {t : I | v ∈ S ∪ Subtype.val '' Y t} = Set.univ := by ext t; simp [hv]
      rw [huniv]
      exact fun ⟨a, _⟩ ⟨b, _⟩ ↦ (h.isTree.connected a b).map
        (⟨fun x ↦ ⟨x, trivial⟩, fun hadj ↦ hadj⟩ : T →g T.induce Set.univ)
    · have hset : {t : I | v ∈ S ∪ Subtype.val '' Y t} = {t : I | ⟨v, hv⟩ ∈ Y t} := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, hv, false_or, Set.mem_image]
        exact ⟨fun ⟨⟨x, _⟩, hx, hxv⟩ ↦ by subst hxv; exact hx, fun ht ↦ ⟨⟨v, hv⟩, ht, rfl⟩⟩
      exact hset ▸ h.preconnected_fiber ⟨v, hv⟩

/-- Width bound for `IsTreeDecomposition.ofInduceCompl` when `S` is finite. -/
theorem IsTreeDecompositionOfWidthLe.ofInduceCompl {S : Set V} {Y : I → Set (Sᶜ : Set V)}
    (h : (G.induce Sᶜ).IsTreeDecompositionOfWidthLe T Y k) (hS : S.Finite) :
    G.IsTreeDecompositionOfWidthLe T (fun t ↦ S ∪ Subtype.val '' Y t) (k + S.ncard) := by
  refine ⟨h.1.ofInduceCompl, fun t ↦ ⟨hS.union ((h.2 t).1.image Subtype.val), ?_⟩⟩
  dsimp only; have hle := Set.ncard_union_le S (Subtype.val '' Y t)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hle; have := (h.2 t).2; omega

/-- Deleting a vertex subset `S` reduces treewidth by at most `S.ncard`. -/
theorem treewidth_le_treewidth_induce_compl_add_ncard [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.treewidth ≤ (G.induce Sᶜ).treewidth + S.ncard := by
  obtain ⟨n, T, Y, hTD⟩ := (G.induce Sᶜ).hasTreewidthLe_treewidth
  exact treewidth_le_iff_hasTreewidthLe.mpr (.of_finite (hTD.ofInduceCompl (Set.toFinite S)))

/-- Every simple graph on a finite subsingleton vertex type has treewidth `0`. -/
theorem treewidth_eq_zero_of_subsingleton [Finite V] [Subsingleton V] (G : SimpleGraph V) :
    G.treewidth = 0 := by
  have h := G.treewidth_le_natCard_sub_one
  have hc : Nat.card V ≤ 1 := by
    let _ : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr ‹_›
  omega

/-- The induced subgraph on `Set.univ` has the same treewidth as `G`. -/
@[simp] theorem treewidth_induce_univ (G : SimpleGraph V) :
    (G.induce Set.univ).treewidth = G.treewidth :=
  Iso.treewidth_eq ⟨⟨Subtype.val, fun v ↦ ⟨v, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

/-- Every finite simple graph admits a tree decomposition on `Fin n` of width `≤ G.treewidth`. -/
theorem exists_isTreeDecompositionOfWidthLe_treewidth [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecompositionOfWidthLe T X G.treewidth := G.hasTreewidthLe_treewidth
end TreewidthHelpers

/-! ### 3. Rooted-Tree Bridge and Nice Tree Decompositions -/
section NiceTreeDecomp
variable {V I J : Type*}
private theorem mem_support_of_isTreeCut_walk {T : SimpleGraph I} {S : Set I} {u v a b : I}
    (h : T.IsTreeCut S u v) (p : T.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    u ∈ p.support ∧ v ∈ p.support := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons _ y _ hadj q ih =>
    by_cases hy : y ∈ S
    · obtain ⟨hu, hv⟩ := ih hy hb; exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
    · obtain ⟨rfl, rfl⟩ := h.unique_crossing hadj ha hy
      exact ⟨Walk.start_mem_support _, List.mem_cons_of_mem _ q.start_mem_support⟩

/-- In a rooted tree `(T, r)`, the sector of a child `c` of `p` equals `T.bridgeReachSet c p`. -/
theorem IsTree.sector_eq_bridgeReachSet_of_isChild {T : SimpleGraph I} (hT : T.IsTree) {r p c : I}
    (hc : hT.IsChild r p c) : hT.sector r c = T.bridgeReachSet c p := by
  classical
  have hrp : r ∈ T.bridgeReachSet p c := by
    rw [mem_bridgeReachSet]
    exact (reachable_deleteEdges_iff_exists_walk.mpr ⟨hT.uniquePath r p, fun he ↦ hc.ne
      (hT.isAncestor_antisymm hc.isAncestor (Walk.snd_mem_support_of_mem_edges _ he))⟩).symm
  ext x; simp only [IsTree.mem_sector_iff]
  refine ⟨fun hcx ↦ by_contra fun hnot ↦ ?_, fun hx ↦ ?_⟩
  · have hx_p : x ∈ T.bridgeReachSet p c :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        (hT.isBridge_of_adj hc.adj.symm) x).mpr hnot
    obtain ⟨w, hw⟩ := reachable_deleteEdges_iff_exists_walk.mp
      ((mem_bridgeReachSet.mp hrp).symm.trans (mem_bridgeReachSet.mp hx_p))
    have hconcat : hT.uniquePath r x =
        ((hT.uniquePath r p).concat hc.adj).append (hT.uniquePath c x) := by
      rw [← hT.isAcyclic.path_concat (hT.uniquePath_isPath r p) (hT.uniquePath_isPath r c)
        hc.adj hc.isAncestor, hT.uniquePath_append_of_mem_support hcx]
    exact hw (Walk.edges_toPath_subset_edges w <| by
      rw [hT.uniquePath_eq_of_isPath w.toPath.2, hconcat, Walk.edges_append, List.mem_append]
      left; simp)
  · have hr_not : r ∉ T.bridgeReachSet c p :=
      Set.disjoint_left.mp (hT.isBridge_of_adj hc.adj).disjoint_bridgeReachSet hrp
    rw [hT.isAncestor_def, ← hT.uniquePath_reverse x r, Walk.support_reverse, List.mem_reverse]
    exact (mem_support_of_isTreeCut_walk (hT.isTreeCut_bridgeReachSet hc.adj.symm)
      (hT.uniquePath x r) hx hr_not).1

/-- In a rooted tree `(T, r)`, the unique path between `s₁ ∈ sector r t` and `s₂ ∉ sector r t`
passes through `t`. -/
theorem IsTree.mem_uniquePath_of_mem_sector_notMem_sector {T : SimpleGraph I} (hT : T.IsTree)
    {r t s₁ s₂ : I} (h₁ : s₁ ∈ hT.sector r t) (h₂ : s₂ ∉ hT.sector r t) :
    t ∈ (hT.uniquePath s₁ s₂).support := by
  have hch := hT.isChild_treeParent (o := r) (fun (h : t = r) ↦ by subst h; exact h₂ (by simp))
  rw [hT.sector_eq_bridgeReachSet_of_isChild hch] at h₁ h₂
  exact (mem_support_of_isTreeCut_walk (hT.isTreeCut_bridgeReachSet hch.adj.symm)
    (hT.uniquePath s₁ s₂) h₁ h₂).1

/-- In a rooted tree `(T, r)`, the unique path between vertices in the sectors of two distinct
children `c₁ ≠ c₂` of `t` passes through `t`. -/
theorem IsTree.mem_uniquePath_of_isChild_ne {T : SimpleGraph I} (hT : T.IsTree)
    {r t c₁ c₂ s₁ s₂ : I} (hc₁ : hT.IsChild r t c₁) (hc₂ : hT.IsChild r t c₂) (hne : c₁ ≠ c₂)
    (h₁ : s₁ ∈ hT.sector r c₁) (h₂ : s₂ ∈ hT.sector r c₂) :
    t ∈ (hT.uniquePath s₁ s₂).support := by
  have hnot : s₂ ∉ hT.sector r c₁ :=
    Set.disjoint_right.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) h₂
  rw [hT.sector_eq_bridgeReachSet_of_isChild hc₁] at h₁ hnot
  exact (mem_support_of_isTreeCut_walk (hT.isTreeCut_bridgeReachSet hc₁.adj.symm)
    (hT.uniquePath s₁ s₂) h₁ hnot).2

/-- The strict descendants `hT.sector r t \ {t}` equal the union of `hT.sector r c` over all
children `c` of `t`. -/
theorem IsTree.sector_diff_singleton_eq_biUnion_children {T : SimpleGraph I} (hT : T.IsTree)
    (r t : I) : hT.sector r t \ {t} = ⋃ c ∈ hT.children r t, hT.sector r c := by
  ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_iUnion, IsTree.mem_children_iff]
  rw [hT.mem_sector_ne_iff_existsUnique_child]
  exact ⟨fun ⟨c, hc, _⟩ ↦ ⟨c, hc.1, hc.2⟩, fun ⟨c, hc, hx⟩ ↦ ⟨c, ⟨hc, hx⟩, fun c' ⟨hc', hx'⟩ ↦
    by_contra fun hne ↦ Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc' hc hne) hx' hx⟩⟩

/-- Graph isomorphisms preserve the rooted-tree ancestor relation. -/
theorem IsTree.isAncestor_comap_iso {T : SimpleGraph I} {T' : SimpleGraph J}
    (hT : T.IsTree) (e : T' ≃g T) {r u v : J} :
    (e.isTree_iff.mpr hT).IsAncestor r u v ↔ hT.IsAncestor (e r) (e u) (e v) := by
  have hmap : ((e.isTree_iff.mpr hT).uniquePath r v).map e.toHom = hT.uniquePath (e r) (e v) :=
    hT.uniquePath_eq_of_isPath (((e.isTree_iff.mpr hT).uniquePath_isPath r v).map e.injective)
  rw [IsTree.isAncestor_def, IsTree.isAncestor_def, ← hmap, Walk.support_map]
  simp [e.injective.eq_iff]

/-- Graph isomorphisms preserve the rooted-tree child relation. -/
theorem IsTree.isChild_comap_iso {T : SimpleGraph I} {T' : SimpleGraph J}
    (hT : T.IsTree) (e : T' ≃g T) {r u v : J} :
    (e.isTree_iff.mpr hT).IsChild r u v ↔ hT.IsChild (e r) (e u) (e v) := by
  rw [IsTree.isChild_def, IsTree.isChild_def, e.map_rel_iff, hT.isAncestor_comap_iso e]

section NodeTypes
variable {T : SimpleGraph I} (hT : T.IsTree) (r : I) (X : I → Set V) (t : I)
/-- A *base node* (leaf): distinct from `r`, having no children, and empty bag `X t = ∅`. -/
def IsBaseNode : Prop := t ≠ r ∧ (∀ c, ¬ hT.IsChild r t c) ∧ X t = ∅

/-- An *introduce node*: unique child `c` and `X t = insert u (X c)` for some `u ∉ X c`. -/
def IsIntroduceNode : Prop :=
  ∃ c, (∀ c', hT.IsChild r t c' ↔ c' = c) ∧ ∃ u : V, u ∉ X c ∧ X t = insert u (X c)

/-- A *forget node*: unique child `c` and `X c = insert u (X t)` for some `u ∉ X t`. -/
def IsForgetNode : Prop :=
  ∃ c, (∀ c', hT.IsChild r t c' ↔ c' = c) ∧ ∃ u : V, u ∉ X t ∧ X c = insert u (X t)

/-- A *join node*: two distinct children `c₁ ≠ c₂` with `X t = X c₁ = X c₂`. -/
def IsJoinNode : Prop :=
  ∃ c₁ c₂, c₁ ≠ c₂ ∧ (∀ c, hT.IsChild r t c ↔ c = c₁ ∨ c = c₂) ∧ X t = X c₁ ∧ X t = X c₂

lemma isBaseNode_def :
    IsBaseNode hT r X t = (t ≠ r ∧ (∀ c, ¬ hT.IsChild r t c) ∧ X t = ∅) := rfl

@[simp, grind =] lemma isBaseNode_iff :
    IsBaseNode hT r X t ↔ t ≠ r ∧ (∀ c, ¬ hT.IsChild r t c) ∧ X t = ∅ := Iff.rfl

lemma isIntroduceNode_def : IsIntroduceNode hT r X t =
    (∃ c, (∀ c', hT.IsChild r t c' ↔ c' = c) ∧ ∃ u : V, u ∉ X c ∧ X t = insert u (X c)) := rfl

@[simp, grind =] lemma isIntroduceNode_iff : IsIntroduceNode hT r X t ↔
    ∃ c, (∀ c', hT.IsChild r t c' ↔ c' = c) ∧ ∃ u : V, u ∉ X c ∧ X t = insert u (X c) := Iff.rfl

lemma isForgetNode_def : IsForgetNode hT r X t =
    (∃ c, (∀ c', hT.IsChild r t c' ↔ c' = c) ∧ ∃ u : V, u ∉ X t ∧ X c = insert u (X t)) := rfl

@[simp, grind =] lemma isForgetNode_iff : IsForgetNode hT r X t ↔
    ∃ c, (∀ c', hT.IsChild r t c' ↔ c' = c) ∧ ∃ u : V, u ∉ X t ∧ X c = insert u (X t) := Iff.rfl

lemma isJoinNode_def : IsJoinNode hT r X t = (∃ c₁ c₂, c₁ ≠ c₂ ∧
    (∀ c, hT.IsChild r t c ↔ c = c₁ ∨ c = c₂) ∧ X t = X c₁ ∧ X t = X c₂) := rfl

@[simp, grind =] lemma isJoinNode_iff : IsJoinNode hT r X t ↔ ∃ c₁ c₂, c₁ ≠ c₂ ∧
    (∀ c, hT.IsChild r t c ↔ c = c₁ ∨ c = c₂) ∧ X t = X c₁ ∧ X t = X c₂ := Iff.rfl
end NodeTypes

/-- A *nice tree decomposition* of `G` rooted at `r` is a tree decomposition `(T, X)` with empty
root bag `X r = ∅` whose every vertex is a base, introduce, forget, or join node. -/
def IsNiceTreeDecomposition (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) (r : I) :
    Prop :=
  ∃ hTD : G.IsTreeDecomposition T X, X r = ∅ ∧
    ∀ t : I, IsBaseNode hTD.isTree r X t ∨ IsIntroduceNode hTD.isTree r X t ∨
      IsForgetNode hTD.isTree r X t ∨ IsJoinNode hTD.isTree r X t

lemma isNiceTreeDecomposition_def (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) (r : I) :
    G.IsNiceTreeDecomposition T X r = (∃ hTD : G.IsTreeDecomposition T X, X r = ∅ ∧
      ∀ t : I, IsBaseNode hTD.isTree r X t ∨ IsIntroduceNode hTD.isTree r X t ∨
        IsForgetNode hTD.isTree r X t ∨ IsJoinNode hTD.isTree r X t) := rfl
section NiceAPI
variable {G : SimpleGraph V} {T : SimpleGraph I} {T' : SimpleGraph J} {X : I → Set V} {r : I}
@[simp, grind =] lemma isNiceTreeDecomposition_iff :
    G.IsNiceTreeDecomposition T X r ↔ ∃ hTD : G.IsTreeDecomposition T X, X r = ∅ ∧
      ∀ t : I, IsBaseNode hTD.isTree r X t ∨ IsIntroduceNode hTD.isTree r X t ∨
        IsForgetNode hTD.isTree r X t ∨ IsJoinNode hTD.isTree r X t := Iff.rfl

theorem IsNiceTreeDecomposition.isTreeDecomposition (h : G.IsNiceTreeDecomposition T X r) :
    G.IsTreeDecomposition T X := h.1

theorem IsNiceTreeDecomposition.isTree (h : G.IsNiceTreeDecomposition T X r) : T.IsTree :=
  h.1.isTree

theorem IsNiceTreeDecomposition.bag_root_eq_empty (h : G.IsNiceTreeDecomposition T X r) :
    X r = ∅ := h.2.1

theorem IsNiceTreeDecomposition.node_cases (h : G.IsNiceTreeDecomposition T X r) (t : I) :
    IsBaseNode h.isTree r X t ∨ IsIntroduceNode h.isTree r X t ∨
      IsForgetNode h.isTree r X t ∨ IsJoinNode h.isTree r X t := h.2.2 t

/-- Reindexing a nice tree decomposition along a graph isomorphism `e : T' ≃g T`. -/
theorem IsNiceTreeDecomposition.comap_treeIso (h : G.IsNiceTreeDecomposition T X r) (e : T' ≃g T) :
    G.IsNiceTreeDecomposition T' (X ∘ e) (e.symm r) := by
  refine ⟨h.isTreeDecomposition.comap_treeIso e, by simp [h.bag_root_eq_empty], fun t ↦ ?_⟩
  have hch : ∀ u v : J, (h.isTreeDecomposition.comap_treeIso e).isTree.IsChild (e.symm r) u v ↔
      h.isTree.IsChild r (e u) (e v) := fun u v ↦ by
    simpa [e.apply_symm_apply] using h.isTree.isChild_comap_iso e (r := e.symm r) (u := u) (v := v)
  rcases h.node_cases (e t) with hb | ⟨c, hc, u, hu, hX⟩ | ⟨c, hc, u, hu, hX⟩ |
      ⟨c₁, c₂, hne, hc, hX₁, hX₂⟩
  · exact .inl ⟨fun ht ↦ hb.1 (by rw [ht, e.apply_symm_apply]),
      fun c hc ↦ hb.2.1 (e c) ((hch t c).mp hc), hb.2.2⟩
  · exact .inr (.inl ⟨e.symm c, fun c' ↦ by rw [hch, hc, e.eq_symm_apply], u,
      by simpa using hu, by simpa using hX⟩)
  · exact .inr (.inr (.inl ⟨e.symm c, fun c' ↦ by rw [hch, hc, e.eq_symm_apply], u, hu,
      by simpa using hX⟩))
  · exact .inr (.inr (.inr ⟨e.symm c₁, e.symm c₂, fun heq ↦ hne (e.symm.injective heq),
      fun c ↦ by rw [hch, hc, e.eq_symm_apply, e.eq_symm_apply],
      by simpa using hX₁, by simpa using hX₂⟩))

private lemma exists_fin_three_cover_neighborSet (h : G.IsNiceTreeDecomposition T X r) (t : I) :
    ∃ a b c : I, T.neighborSet t ⊆ {a, b, c} := by
  have sub_of : ∀ S : Set I, (∀ c, h.isTree.IsChild r t c → c ∈ S) →
      T.neighborSet t ⊆ insert (h.isTree.treeParent r t) S := fun S hS w hw ↦
    ((h.isTree.adj_iff_isChild_or_isChild (o := r)).mp hw).elim
      (fun hc ↦ .inr (hS w hc)) (fun hp ↦ .inl (h.isTree.isAncestor_treeParent_of_isChild hp).symm)
  let p := h.isTree.treeParent r t
  rcases h.node_cases t with hb | ⟨c, hc, -⟩ | ⟨c, hc, -⟩ | ⟨c₁, c₂, -, hc, -⟩
  · exact ⟨p, p, p, (sub_of ∅ fun _ hc ↦ (hb.2.1 _ hc).elim).trans (by simp [p])⟩
  · exact ⟨p, c, c, (sub_of {c} fun _ hw ↦ (hc _).mp hw).trans (by intro _ hx; simp at hx ⊢; tauto)⟩
  · exact ⟨p, c, c, (sub_of {c} fun _ hw ↦ (hc _).mp hw).trans (by intro _ hx; simp at hx ⊢; tauto)⟩
  · exact ⟨p, c₁, c₂, sub_of {c₁, c₂} fun _ hw ↦ (hc _).mp hw⟩

/-- Every vertex in a nice tree decomposition has finite neighborhood. -/
theorem IsNiceTreeDecomposition.finite_neighborSet (h : G.IsNiceTreeDecomposition T X r) (t : I) :
    (T.neighborSet t).Finite :=
  let ⟨_, _, _, hsub⟩ := exists_fin_three_cover_neighborSet h t
  (((Set.finite_singleton _).insert _).insert _).subset hsub

/-- Every vertex in a nice tree decomposition has at most `3` neighbors. -/
theorem IsNiceTreeDecomposition.ncard_neighborSet_le_three (h : G.IsNiceTreeDecomposition T X r)
    (t : I) : (T.neighborSet t).ncard ≤ 3 :=
  let ⟨a, b, c, hsub⟩ := exists_fin_three_cover_neighborSet h t
  (Set.ncard_le_ncard hsub (((Set.finite_singleton c).insert b).insert a)).trans
    ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (by simp)) 1))

/-- Every vertex in a locally finite nice tree decomposition has degree at most `3`. -/
theorem IsNiceTreeDecomposition.degree_le_three [T.LocallyFinite]
    (h : G.IsNiceTreeDecomposition T X r) (t : I) : T.degree t ≤ 3 :=
  have hcard : (T.neighborSet t).ncard = T.degree t := by
    rw [← coe_neighborFinset, Set.ncard_coe_finset]; rfl
  hcard ▸ h.ncard_neighborSet_le_three t
end NiceAPI
end NiceTreeDecomp

/-! ### 4. Below-Bag Sets (`SimpleGraph.belowBagSet`) and Separator Properties -/
section BelowBagSet
variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
/-- The set of vertices appearing in bags strictly below `t` in the rooted tree `(T, r)`,
excluding `X t`: `(⋃ s ∈ hT.sector r t \ {t}, X s) \ X t`. -/
def belowBagSet (hT : T.IsTree) (r : I) (X : I → Set V) (t : I) : Set V :=
  (⋃ s ∈ hT.sector r t \ {t}, X s) \ X t

lemma belowBagSet_def (hT : T.IsTree) (r : I) (X : I → Set V) (t : I) :
    belowBagSet hT r X t = (⋃ s ∈ hT.sector r t \ {t}, X s) \ X t := rfl

@[simp, grind =] lemma mem_belowBagSet_iff (hT : T.IsTree) {r t : I} {v : V} :
    v ∈ belowBagSet hT r X t ↔ (∃ s ∈ hT.sector r t, s ≠ t ∧ v ∈ X s) ∧ v ∉ X t := by
  simp only [belowBagSet, Set.mem_sdiff, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]; tauto

private lemma mem_belowBagSet_exists_child {hT : T.IsTree} {r t : I} {v : V}
    (hv : v ∈ belowBagSet hT r X t) : ∃ c, hT.IsChild r t c ∧ ∃ s ∈ hT.sector r c, v ∈ X s := by
  obtain ⟨⟨s, hs, hne, hvs⟩, _⟩ := (mem_belowBagSet_iff hT).mp hv
  obtain ⟨c, ⟨hc, hsc⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := r)).mp ⟨hs, hne⟩
  exact ⟨c, hc, s, hsc, hvs⟩

/-- Any bag `X s` containing `v ∈ belowBagSet hTD.isTree r X t` lies strictly below `t`. -/
theorem IsTreeDecomposition.mem_sector_ne_of_mem_belowBagSet (hTD : G.IsTreeDecomposition T X)
    {r t s : I} {v : V} (hv : v ∈ belowBagSet hTD.isTree r X t) (hvs : v ∈ X s) :
    s ∈ hTD.isTree.sector r t ∧ s ≠ t := by
  obtain ⟨⟨s₁, hs₁, -, hvs₁⟩, hvt⟩ := (mem_belowBagSet_iff hTD.isTree).mp hv
  refine ⟨?_, fun hst ↦ hvt (hst ▸ hvs)⟩
  by_contra hnot
  exact hvt ((hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
    (hTD.preconnected_fiber v)) hvs₁ hvs (hTD.isTree.uniquePath_isPath s₁ s)
    (hTD.isTree.mem_uniquePath_of_mem_sector_notMem_sector hs₁ hnot))

/-- If the root bag `X r` is empty, then `belowBagSet hTD.isTree r X r = Set.univ`. -/
theorem IsTreeDecomposition.belowBagSet_root_of_bag_eq_empty (hTD : G.IsTreeDecomposition T X)
    {r : I} (hr : X r = ∅) : belowBagSet hTD.isTree r X r = Set.univ := by
  ext v; simp only [mem_belowBagSet_iff, IsTree.sector_root, Set.mem_univ, true_and, hr,
    Set.mem_empty_iff_false, not_false_eq_true, and_true, iff_true]
  obtain ⟨s, hs⟩ := hTD.exists_mem_of_vertex v
  exact ⟨s, fun hsr ↦ by subst hsr; simp [hr] at hs, hs⟩

/-- Monotonicity of `belowBagSet` along the ancestor order: `s` below `t` implies `H_s ⊆ H_t`. -/
theorem IsTreeDecomposition.belowBagSet_mono_of_isAncestor (hTD : G.IsTreeDecomposition T X)
    {r t s : I} (hanc : hTD.isTree.IsAncestor r t s) :
    belowBagSet hTD.isTree r X s ⊆ belowBagSet hTD.isTree r X t := fun v hv ↦ by
  obtain ⟨⟨w, hws, hwne, hvw⟩, _⟩ := (mem_belowBagSet_iff hTD.isTree).mp hv
  refine (mem_belowBagSet_iff hTD.isTree).mpr ⟨⟨w, hTD.isTree.isAncestor_trans hanc hws,
    fun hwt ↦ hwne (hTD.isTree.isAncestor_antisymm hws (hwt ▸ hanc)).symm, hvw⟩, fun hvt ↦ ?_⟩
  obtain ⟨hts, hne⟩ := hTD.mem_sector_ne_of_mem_belowBagSet hv hvt
  exact hne (hTD.isTree.isAncestor_antisymm hanc hts)

/-- Monotonicity of `belowBagSet` from child to parent. -/
theorem IsTreeDecomposition.belowBagSet_mono_of_isChild (hTD : G.IsTreeDecomposition T X)
    {r t c : I} (hc : hTD.isTree.IsChild r t c) :
    belowBagSet hTD.isTree r X c ⊆ belowBagSet hTD.isTree r X t :=
  hTD.belowBagSet_mono_of_isAncestor hc.isAncestor

/-- At a base node `t`, `belowBagSet hT r X t = ∅`. -/
theorem IsBaseNode.belowBagSet_eq_empty {hT : T.IsTree} {r t : I} (h : IsBaseNode hT r X t) :
    belowBagSet hT r X t = ∅ := Set.eq_empty_of_forall_notMem fun _ hv ↦
  let ⟨c, hc, _⟩ := mem_belowBagSet_exists_child hv; h.2.1 c hc

/-- At an introduce node `t` with unique child `c`, `belowBagSet` is unchanged (`H_t = H_c`). -/
theorem IsIntroduceNode.belowBagSet_eq (hTD : G.IsTreeDecomposition T X) {r t c : I} {u : V}
    (hc : ∀ c', hTD.isTree.IsChild r t c' ↔ c' = c) (hX : X t = insert u (X c)) :
    belowBagSet hTD.isTree r X t = belowBagSet hTD.isTree r X c := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (hTD.belowBagSet_mono_of_isChild ((hc c).mpr rfl))
  have hvc : v ∉ X c := fun h ↦ ((mem_belowBagSet_iff _).mp hv).2 (hX ▸ Set.mem_insert_of_mem u h)
  obtain ⟨c', hc', s, hsc', hvs⟩ := mem_belowBagSet_exists_child hv
  exact (mem_belowBagSet_iff hTD.isTree).mpr
    ⟨⟨s, ((hc c').mp hc') ▸ hsc', fun hsc ↦ hvc (hsc ▸ hvs), hvs⟩, hvc⟩

/-- Existential form of `IsIntroduceNode.belowBagSet_eq`. -/
theorem IsIntroduceNode.exists_belowBagSet_eq (hTD : G.IsTreeDecomposition T X) {r t : I}
    (h : IsIntroduceNode hTD.isTree r X t) :
    ∃ c, hTD.isTree.IsChild r t c ∧ belowBagSet hTD.isTree r X t = belowBagSet hTD.isTree r X c :=
  let ⟨c, hc, _, _, hX⟩ := h; ⟨c, (hc c).mpr rfl, IsIntroduceNode.belowBagSet_eq hTD hc hX⟩

/-- At a forget node `t` with unique child `c` forgetting `u` (`X c = insert u (X t)`),
`belowBagSet t = insert u (belowBagSet c)`. -/
theorem IsForgetNode.belowBagSet_eq_insert (hTD : G.IsTreeDecomposition T X) {r t c : I} {u : V}
    (hc : ∀ c', hTD.isTree.IsChild r t c' ↔ c' = c) (hu : u ∉ X t) (hX : X c = insert u (X t)) :
    belowBagSet hTD.isTree r X t = insert u (belowBagSet hTD.isTree r X c) := by
  have hct : hTD.isTree.IsChild r t c := (hc c).mpr rfl
  refine Set.ext fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ hv.elim (fun hvu ↦ hvu ▸
    (mem_belowBagSet_iff _).mpr ⟨⟨c, hct.isAncestor, hct.ne.symm, hX ▸ Set.mem_insert u _⟩, hu⟩)
    (hTD.belowBagSet_mono_of_isChild hct ·)⟩
  by_cases hvu : v = u
  · exact .inl hvu
  · have hvc : v ∉ X c := fun h ↦ (hX ▸ h).elim hvu ((mem_belowBagSet_iff _).mp hv).2
    obtain ⟨c', hc', s, hsc', hvs⟩ := mem_belowBagSet_exists_child hv
    exact .inr ((mem_belowBagSet_iff _).mpr
      ⟨⟨s, ((hc c').mp hc') ▸ hsc', fun hsc ↦ hvc (hsc ▸ hvs), hvs⟩, hvc⟩)

/-- Inclusion form for a forget node: `belowBagSet t ⊆ insert u (belowBagSet c)`. -/
theorem IsForgetNode.belowBagSet_subset_insert (hTD : G.IsTreeDecomposition T X) {r t c : I}
    {u : V} (hc : ∀ c', hTD.isTree.IsChild r t c' ↔ c' = c) (hu : u ∉ X t)
    (hX : X c = insert u (X t)) :
    belowBagSet hTD.isTree r X t ⊆ insert u (belowBagSet hTD.isTree r X c) :=
  (IsForgetNode.belowBagSet_eq_insert hTD hc hu hX).subset

/-- At a join node `t` with distinct children `c₁, c₂` (`X t = X c₁ = X c₂`),
`belowBagSet t = belowBagSet c₁ ∪ belowBagSet c₂`. -/
theorem IsJoinNode.belowBagSet_eq_union (hTD : G.IsTreeDecomposition T X) {r t c₁ c₂ : I}
    (hc : ∀ c, hTD.isTree.IsChild r t c ↔ c = c₁ ∨ c = c₂)
    (hX₁ : X t = X c₁) (hX₂ : X t = X c₂) :
    belowBagSet hTD.isTree r X t =
      belowBagSet hTD.isTree r X c₁ ∪ belowBagSet hTD.isTree r X c₂ := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (Set.union_subset
    (hTD.belowBagSet_mono_of_isChild ((hc c₁).mpr (.inl rfl)))
    (hTD.belowBagSet_mono_of_isChild ((hc c₂).mpr (.inr rfl))))
  have hvt := ((mem_belowBagSet_iff _).mp hv).2
  obtain ⟨c', hc', s, hsc', hvs⟩ := mem_belowBagSet_exists_child hv
  rcases (hc c').mp hc' with rfl | rfl
  · exact .inl ((mem_belowBagSet_iff _).mpr
      ⟨⟨s, hsc', fun h ↦ hvt (hX₁ ▸ h ▸ hvs), hvs⟩, hX₁ ▸ hvt⟩)
  · exact .inr ((mem_belowBagSet_iff _).mpr
      ⟨⟨s, hsc', fun h ↦ hvt (hX₂ ▸ h ▸ hvs), hvs⟩, hX₂ ▸ hvt⟩)

/-- The below-bag sets of any two distinct children `c₁ ≠ c₂` of `t` are disjoint. -/
theorem IsJoinNode.disjoint_belowBagSet (hTD : G.IsTreeDecomposition T X) {r t c₁ c₂ : I}
    (hc₁ : hTD.isTree.IsChild r t c₁) (hc₂ : hTD.isTree.IsChild r t c₂) (hne : c₁ ≠ c₂) :
    Disjoint (belowBagSet hTD.isTree r X c₁) (belowBagSet hTD.isTree r X c₂) :=
  Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    let ⟨⟨_, hs₂, _, hvs₂⟩, _⟩ := (mem_belowBagSet_iff hTD.isTree).mp hv₂
    Set.disjoint_left.mp (hTD.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hne)
      (hTD.mem_sector_ne_of_mem_belowBagSet hv₁ hvs₂).1 hs₂

/-- No edge of `G` joins the below-bag sets of two distinct children `c₁ ≠ c₂` of `t`. -/
theorem IsJoinNode.not_adj_belowBagSet (hTD : G.IsTreeDecomposition T X) {r t c₁ c₂ : I}
    (hc₁ : hTD.isTree.IsChild r t c₁) (hc₂ : hTD.isTree.IsChild r t c₂) (hne : c₁ ≠ c₂)
    {u v : V} (hu : u ∈ belowBagSet hTD.isTree r X c₁) (hv : v ∈ belowBagSet hTD.isTree r X c₂) :
    ¬ G.Adj u v := fun hadj ↦
  let ⟨_, hus, hvs⟩ := hTD.exists_bag_of_adj hadj
  Set.disjoint_left.mp (hTD.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hne)
    (hTD.mem_sector_ne_of_mem_belowBagSet hu hus).1
    (hTD.mem_sector_ne_of_mem_belowBagSet hv hvs).1

/-- For any node `t` whose bag `X t` is finite with `(X t).ncard ≤ w`,
`(belowBagSet t, X t, (belowBagSet t ∪ X t)ᶜ)` is a `w`-separation triple of `G`. -/
theorem IsTreeDecomposition.isSeparationTriple_belowBagSet (hTD : G.IsTreeDecomposition T X)
    (r t : I) {w : ℕ} (hfin : (X t).Finite) (hcard : (X t).ncard ≤ w) :
    G.IsSeparationTriple w (belowBagSet hTD.isTree r X t) (X t)
      (belowBagSet hTD.isTree r X t ∪ X t)ᶜ := by
  refine ⟨hfin, hcard, Set.disjoint_left.mpr fun _ hx ↦ ((mem_belowBagSet_iff _).mp hx).2,
    Set.disjoint_left.mpr fun _ hx h2 ↦ h2 (.inl hx),
    Set.disjoint_left.mpr fun _ hx h2 ↦ h2 (.inr hx), Set.union_compl_self _,
    fun u v hu hv hadj ↦ ?_⟩
  obtain ⟨s, hus, hvs⟩ := hTD.exists_bag_of_adj hadj
  obtain ⟨hs, hsne⟩ := hTD.mem_sector_ne_of_mem_belowBagSet hu hus
  by_cases hvt : v ∈ X t
  · exact hv (.inr hvt)
  · exact hv (.inl ((mem_belowBagSet_iff hTD.isTree).mpr ⟨⟨s, hs, hsne, hvs⟩, hvt⟩))
end BelowBagSet

/-! ### 5. Unconditional Kloks Nice Tree Decomposition Theorem -/
section KloksTheorem
variable {V : Type*}
section AttachTreeRooted
variable {I₁ I₂ : Type*} {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
private lemma attachTree_support_inr_inr (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (a : I₁) (b r₂ w : I₂) :
    ((isTree_attachTree h₁ h₂ a b).uniquePath (.inr r₂) (.inr w)).support =
      (h₂.uniquePath r₂ w).support.map Sum.inr := by
  let q : (attachTree T₁ T₂ a b).Walk (.inr r₂) (.inr w) :=
    (h₂.uniquePath r₂ w).map (attachTreeInrHom T₁ T₂ a b)
  have hq : q.IsPath :=
    (h₂.uniquePath_isPath r₂ w).map (f := attachTreeInrHom T₁ T₂ a b) Sum.inr_injective
  rw [← (isTree_attachTree h₁ h₂ a b).uniquePath_eq_of_isPath hq]
  exact Walk.support_map (attachTreeInrHom T₁ T₂ a b) (h₂.uniquePath r₂ w)

private lemma attachTree_support_inr_inl (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (a : I₁) (b r₂ : I₂)
    (y : I₁) : ((isTree_attachTree h₁ h₂ a b).uniquePath (.inr r₂) (.inl y)).support =
      (h₂.uniquePath r₂ b).support.map Sum.inr ++ (h₁.uniquePath a y).support.map Sum.inl := by
  let p₂ : (attachTree T₁ T₂ a b).Walk (.inr r₂) (.inr b) :=
    (h₂.uniquePath r₂ b).map (attachTreeInrHom T₁ T₂ a b)
  let p₁ : (attachTree T₁ T₂ a b).Walk (.inl a) (.inl y) :=
    (h₁.uniquePath a y).map (attachTreeInlHom T₁ T₂ a b)
  let hadj : (attachTree T₁ T₂ a b).Adj (.inr b) (.inl a) := ⟨rfl, rfl⟩
  let w : (attachTree T₁ T₂ a b).Walk (.inr r₂) (.inl y) := p₂.append (.cons hadj p₁)
  have hp₂ : p₂.support = (h₂.uniquePath r₂ b).support.map Sum.inr :=
    Walk.support_map (attachTreeInrHom T₁ T₂ a b) (h₂.uniquePath r₂ b)
  have hp₁ : p₁.support = (h₁.uniquePath a y).support.map Sum.inl :=
    Walk.support_map (attachTreeInlHom T₁ T₂ a b) (h₁.uniquePath a y)
  have hsupp : w.support = (h₂.uniquePath r₂ b).support.map Sum.inr ++
      (h₁.uniquePath a y).support.map Sum.inl := by simp [w, Walk.support_append, hp₂, hp₁]
  have hw : w.IsPath := Walk.IsPath.mk' <| by
    rw [hsupp, List.nodup_append]
    refine ⟨(h₂.uniquePath_isPath r₂ b).support_nodup.map Sum.inr_injective,
      (h₁.uniquePath_isPath a y).support_nodup.map Sum.inl_injective, fun _ hx₂ _ hx₁ hxy ↦ ?_⟩
    rcases List.mem_map.mp hx₂ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩; cases hxy
  rw [← (isTree_attachTree h₁ h₂ a b).uniquePath_eq_of_isPath hw, hsupp]

private lemma attachTree_isChild_inr_inl (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (a : I₁) (b r₂ : I₂)
    (x : I₁) (c : I₁ ⊕ I₂) :
    (isTree_attachTree h₁ h₂ a b).IsChild (.inr r₂) (.inl x) c ↔
      ∃ y : I₁, c = .inl y ∧ h₁.IsChild a x y := by
  cases c with
  | inl y => simp [IsTree.isChild_def, IsTree.isAncestor_def,
      attachTree_support_inr_inl h₁ h₂ a b r₂ y]
  | inr w => simp [IsTree.isChild_def, IsTree.isAncestor_def,
      attachTree_support_inr_inr h₁ h₂ a b r₂ w]

private lemma attachTree_isChild_inr_inr (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (a : I₁) (b r₂ z : I₂)
    (c : I₁ ⊕ I₂) : (isTree_attachTree h₁ h₂ a b).IsChild (.inr r₂) (.inr z) c ↔
      (∃ w : I₂, c = .inr w ∧ h₂.IsChild r₂ z w) ∨ (z = b ∧ c = .inl a) := by
  cases c with
  | inl y =>
    simp only [IsTree.isChild_def, attachTree_adj, IsTree.isAncestor_def,
      attachTree_support_inr_inl h₁ h₂ a b r₂ y, List.mem_append, List.mem_map,
      Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_and, and_false, exists_false,
      false_or, or_false, exists_eq_right]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨rfl, rfl⟩ ↦ ⟨⟨rfl, rfl⟩, Walk.end_mem_support _⟩⟩
  | inr w => simp [IsTree.isChild_def, IsTree.isAncestor_def,
      attachTree_support_inr_inr h₁ h₂ a b r₂ w]

private lemma attachTree_isChild_unit (h₁ : T₁.IsTree) (a : I₁) (c : I₁ ⊕ Unit) :
    (isTree_attachTree h₁ (IsTree.of_subsingleton (G := (⊥ : SimpleGraph Unit))) a ()).IsChild
      (.inr ()) (.inr ()) c ↔ c = .inl a := by
  rw [attachTree_isChild_inr_inr h₁ IsTree.of_subsingleton a () () () c]
  simp only [true_and, or_iff_right_iff_imp]; rintro ⟨⟨⟩, _, hb⟩; exact hb.1.elim
end AttachTreeRooted
private def IsLeafOrNice {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) (X : I → Set V)
    (t : I) : Prop :=
  ((∀ c, ¬ hT.IsChild r t c) ∧ X t = ∅) ∨
    IsIntroduceNode hT r X t ∨ IsForgetNode hT r X t ∨ IsJoinNode hT r X t

private lemma lift_isLeafOrNice {A C : Type*} {Ta : SimpleGraph A} {Tc : SimpleGraph C}
    {hTa : Ta.IsTree} {hTc : Tc.IsTree} {ra : A} {rc : C} {Xa : A → Set V} {Xc : C → Set V}
    (f : A → C) (hf : Function.Injective f) (hbag : ∀ x, Xc (f x) = Xa x)
    (hch : ∀ x c, hTc.IsChild rc (f x) c ↔ ∃ y, c = f y ∧ hTa.IsChild ra x y)
    {x : A} (hx : IsLeafOrNice hTa ra Xa x) : IsLeafOrNice hTc rc Xc (f x) := by
  have huniq : ∀ c, (∀ c', hTa.IsChild ra x c' ↔ c' = c) →
      ∀ c', hTc.IsChild rc (f x) c' ↔ c' = f c := fun c hc c' ↦ by
    rw [hch]; exact ⟨fun ⟨y, hy, hcy⟩ ↦ hy ▸ congrArg f ((hc y).mp hcy),
      fun heq ↦ ⟨c, heq, (hc c).mpr rfl⟩⟩
  rcases hx with ⟨h0, hE⟩ | ⟨c, hc, u, hu, hX⟩ | ⟨c, hc, u, hu, hX⟩ | ⟨c₁, c₂, hne, hc, hX₁, hX₂⟩
  · exact .inl ⟨fun c hc' ↦ let ⟨y, _, hy⟩ := (hch x c).mp hc'; h0 y hy, (hbag x).trans hE⟩
  · exact .inr (.inl ⟨f c, huniq c hc, u, by rwa [hbag], by rw [hbag, hbag, hX]⟩)
  · exact .inr (.inr (.inl ⟨f c, huniq c hc, u, by rwa [hbag], by rw [hbag, hbag, hX]⟩))
  · refine .inr (.inr (.inr ⟨f c₁, f c₂, fun h ↦ hne (hf h), fun c' ↦ ?_,
      by rw [hbag, hbag, hX₁], by rw [hbag, hbag, hX₂]⟩))
    rw [hch]
    exact ⟨fun ⟨y, hy, hcy⟩ ↦ by subst hy; exact ((hc y).mp hcy).imp (congrArg f) (congrArg f),
      fun h ↦ h.elim (fun heq ↦ ⟨c₁, heq, (hc c₁).mpr (.inl rfl)⟩)
        (fun heq ↦ ⟨c₂, heq, (hc c₂).mpr (.inr rfl)⟩)⟩

private def IsNiceBagTree {I : Type*} (T : SimpleGraph I) (X : I → Set V) (r : I) (k : ℕ) : Prop :=
  ∃ hT : T.IsTree, (∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k + 1) ∧
    (∀ v : V, (T.induce {t : I | v ∈ X t}).Preconnected) ∧ ∀ t : I, IsLeafOrNice hT r X t

private def HasNiceBagTree (k : ℕ) (B U : Set V) (bags : Set (Set V)) : Prop :=
  ∃ (I : Type) (_ : Finite I) (T : SimpleGraph I) (X : I → Set V) (r : I),
    IsNiceBagTree T X r k ∧ X r = B ∧ (⋃ t, X t) = U ∧ bags ⊆ Set.range X

private lemma niceBagTree_empty (k : ℕ) :
    IsNiceBagTree (⊥ : SimpleGraph Unit) (fun _ : Unit ↦ (∅ : Set V)) () k :=
  ⟨IsTree.of_subsingleton, fun _ ↦ ⟨Set.finite_empty, by simp⟩,
    fun _ ↦ Preconnected.of_subsingleton, fun _ ↦ .inl ⟨fun _ hc ↦ hc.1.elim, rfl⟩⟩

private lemma niceBagTree_addRoot {I : Type} {T : SimpleGraph I} {X : I → Set V} {r : I} {k : ℕ}
    (h : IsNiceBagTree T X r k) {B : Set V} (hBfin : B.Finite) (hBcard : B.ncard ≤ k + 1)
    (hconn : ∀ v : V, (∃ t : I, v ∈ X t) → v ∈ B → v ∈ X r)
    (hroot : (∃ u : V, u ∉ X r ∧ B = insert u (X r)) ∨ (∃ u : V, u ∉ B ∧ X r = insert u B)) :
    IsNiceBagTree (attachTree T (⊥ : SimpleGraph Unit) r ()) (Sum.elim X (fun _ ↦ B))
      (.inr ()) k := by
  obtain ⟨hT, hbags, hfib, hnodes⟩ := h
  refine ⟨isTree_attachTree hT IsTree.of_subsingleton r (),
    fun s ↦ s.rec hbags fun _ ↦ ⟨hBfin, hBcard⟩,
    fun v ↦ (preconnected_induce_attachTree_iff ..).mpr ⟨hfib v, Preconnected.of_subsingleton,
      fun ⟨t, ht⟩ ⟨⟨⟩, hvB⟩ ↦ ⟨hconn v ⟨t, ht⟩ hvB, hvB⟩⟩, ?_⟩
  rintro (t | ⟨⟩)
  · exact lift_isLeafOrNice Sum.inl Sum.inl_injective (fun _ ↦ rfl)
      (fun x c ↦ attachTree_isChild_inr_inl hT IsTree.of_subsingleton r () () x c) (hnodes t)
  · have hch := attachTree_isChild_unit hT r
    exact hroot.elim (fun ⟨u, hu, hB⟩ ↦ .inr (.inl ⟨.inl r, hch, u, hu, hB⟩))
      (fun ⟨u, hu, hB⟩ ↦ .inr (.inr (.inl ⟨.inl r, hch, u, hu, hB⟩)))

private lemma hasNiceBagTree_forget {k : ℕ} {B₀ B U : Set V} {bags : Set (Set V)}
    (h : HasNiceBagTree k B₀ U bags) (hsub : B ⊆ B₀) : HasNiceBagTree k B U bags := by
  have hgen : ∀ n : ℕ, ∀ B₀ : Set V, HasNiceBagTree k B₀ U bags → B ⊆ B₀ →
      (B₀ \ B).ncard = n → HasNiceBagTree k B U bags := by
    intro n; induction n with
    | zero =>
      rintro B₀ ⟨I, hF, T, X, r, hN, hXr, hU, hcov⟩ hsub hcard
      exact ⟨I, hF, T, X, r, hN, hXr.trans (Set.Subset.antisymm (Set.sdiff_eq_empty.mp
        ((Set.ncard_eq_zero (hXr ▸ (hN.choose_spec.1 r).1).sdiff).mp hcard)) hsub), hU, hcov⟩
    | succ m ih =>
      rintro B₀ ⟨I, _, T, X, r, hN, rfl, hU, hcov⟩ hsub hcard
      obtain ⟨u, huX, huB⟩ := Set.nonempty_of_ncard_ne_zero (s := X r \ B) (by omega)
      let B₁ : Set V := X r \ {u}
      have hstep := niceBagTree_addRoot hN (B := B₁) (hN.choose_spec.1 r).1.sdiff
        ((Set.ncard_le_ncard Set.sdiff_subset (hN.choose_spec.1 r).1).trans (hN.choose_spec.1 r).2)
        (fun _ _ hvB ↦ hvB.1)
        (.inr ⟨u, by simp [B₁], by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem huX]⟩)
      have hUeq : (⋃ t' : I ⊕ Unit, Sum.elim X (fun _ ↦ B₁) t') = U := by
        rw [← hU]; ext v; simp only [Set.mem_iUnion]
        exact ⟨fun ⟨s, hs⟩ ↦ s.rec (fun t ht ↦ ⟨t, ht⟩) (fun _ ht ↦ ⟨r, ht.1⟩) hs,
          fun ⟨t, ht⟩ ↦ ⟨.inl t, ht⟩⟩
      exact ih B₁ ⟨I ⊕ Unit, inferInstance, attachTree T ⊥ r (), Sum.elim X fun _ ↦ B₁, .inr (),
        hstep, rfl, hUeq, fun A hA ↦ let ⟨t, ht⟩ := hcov hA; ⟨.inl t, ht⟩⟩
        (fun x hx ↦ ⟨hsub hx, fun hxu ↦ huB (hxu ▸ hx)⟩) (by
          have hdiff : B₁ \ B = (X r \ B) \ {u} := by ext x; simp [B₁]; tauto
          rw [hdiff, Set.ncard_sdiff_singleton_of_mem (⟨huX, huB⟩ : u ∈ X r \ B), hcard]; omega)
  exact hgen (B₀ \ B).ncard B₀ h hsub rfl

private lemma hasNiceBagTree_introduce {k : ℕ} {B₀ B U : Set V} {bags : Set (Set V)}
    (h : HasNiceBagTree k B₀ U bags) (hsub : B₀ ⊆ B) (hBfin : B.Finite) (hBcard : B.ncard ≤ k + 1)
    (hdisj : Disjoint (B \ B₀) U) : HasNiceBagTree k B (B ∪ U) bags := by
  have hgen : ∀ n : ℕ, ∀ B₀ U : Set V, HasNiceBagTree k B₀ U bags → B₀ ⊆ B →
      Disjoint (B \ B₀) U → (B \ B₀).ncard = n → HasNiceBagTree k B (B ∪ U) bags := by
    intro n; induction n with
    | zero =>
      rintro B₀ U ⟨I, hF, T, X, r, hN, hXr, hU, hcov⟩ hsub _ hcard
      have heq : B₀ = B := Set.Subset.antisymm hsub
        (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero hBfin.sdiff).mp hcard))
      exact ⟨I, hF, T, X, r, hN, hXr.trans heq, by
        rw [hU, Set.union_eq_right.mpr (by rw [← heq, ← hXr, ← hU]; exact Set.subset_iUnion X r)],
        hcov⟩
    | succ m ih =>
      rintro B₀ U ⟨I, _, T, X, r, hN, rfl, rfl, hcov⟩ hsub hdisj hcard
      obtain ⟨u, huB, huXr⟩ := Set.nonempty_of_ncard_ne_zero (s := B \ X r) (by omega)
      have huU : u ∉ ⋃ t, X t := Set.disjoint_left.mp hdisj ⟨huB, huXr⟩
      let B₁ : Set V := insert u (X r)
      have hB₁sub : B₁ ⊆ B := Set.insert_subset huB hsub
      have hstep := niceBagTree_addRoot hN (hBfin.subset hB₁sub)
        ((Set.ncard_le_ncard hB₁sub hBfin).trans hBcard)
        (fun v ⟨t, hvt⟩ hvB₁ ↦ hvB₁.elim (fun heq ↦ (huU (heq ▸ Set.mem_iUnion.mpr ⟨t, hvt⟩)).elim)
          id) (.inl ⟨u, huXr, rfl⟩)
      have hUeq : (⋃ t' : I ⊕ Unit, Sum.elim X (fun _ ↦ B₁) t') = insert u (⋃ t, X t) := by
        ext v; simp only [Set.mem_iUnion, Set.mem_insert_iff]
        exact ⟨fun ⟨s, hs⟩ ↦ s.rec (fun t ht ↦ .inr ⟨t, ht⟩)
          (fun _ ht ↦ ht.elim .inl fun h ↦ .inr ⟨r, h⟩) hs,
          fun h ↦ h.elim (fun heq ↦ ⟨.inr (), .inl heq⟩) fun ⟨t, ht⟩ ↦ ⟨.inl t, ht⟩⟩
      have hBU : B ∪ insert u (⋃ t, X t) = B ∪ (⋃ t, X t) := by
        ext x; simp only [Set.mem_union, Set.mem_insert_iff]
        exact ⟨fun h ↦ h.elim .inl fun hx ↦ hx.elim (fun heq ↦ .inl (heq ▸ huB)) .inr,
          fun h ↦ h.elim .inl fun hx ↦ .inr (.inr hx)⟩
      exact hBU ▸ ih B₁ (insert u (⋃ t, X t)) ⟨I ⊕ Unit, inferInstance, attachTree T ⊥ r (),
        Sum.elim X fun _ ↦ B₁, .inr (), hstep, rfl, hUeq,
        fun A hA ↦ let ⟨t, ht⟩ := hcov hA; ⟨.inl t, ht⟩⟩ hB₁sub
        (Set.disjoint_left.mpr fun x ⟨hB, h1⟩ hxU ↦ hxU.elim (fun hxu ↦ h1 (.inl hxu))
          (Set.disjoint_left.mp hdisj ⟨hB, fun h ↦ h1 (.inr h)⟩)) (by
          have hdiff : B \ B₁ = (B \ X r) \ {u} := by ext x; simp [B₁]; tauto
          rw [hdiff, Set.ncard_sdiff_singleton_of_mem (⟨huB, huXr⟩ : u ∈ B \ X r), hcard]; omega)
  exact hgen (B \ B₀).ncard B₀ U h hsub hdisj rfl

private lemma niceBagTree_join_raw {I₁ I₂ : Type} [Finite I₁] [Finite I₂]
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {X₁ : I₁ → Set V} {X₂ : I₂ → Set V}
    {r₁ : I₁} {r₂ : I₂} {k : ℕ} {B : Set V}
    (h₁ : IsNiceBagTree T₁ X₁ r₁ k) (h₂ : IsNiceBagTree T₂ X₂ r₂ k)
    (hr₁ : X₁ r₁ = B) (hr₂ : X₂ r₂ = B) (hcross : (⋃ t₁, X₁ t₁) ∩ (⋃ t₂, X₂ t₂) ⊆ B) :
    ∃ (I' : Type) (_ : Finite I') (T' : SimpleGraph I') (X' : I' → Set V) (r' : I')
      (hT' : T'.IsTree), IsNiceBagTree T' X' r' k ∧ IsJoinNode hT' r' X' r' ∧ X' r' = B ∧
      (⋃ t', X' t') = (⋃ t₁, X₁ t₁) ∪ (⋃ t₂, X₂ t₂) ∧
      Set.range X₁ ⊆ Set.range X' ∧ Set.range X₂ ⊆ Set.range X' := by
  obtain ⟨hT₁, hbags₁, hfib₁, hnodes₁⟩ := h₁; obtain ⟨hT₂, hbags₂, hfib₂, hnodes₂⟩ := h₂
  have hU : (⊥ : SimpleGraph Unit).IsTree := IsTree.of_subsingleton
  let Tm := attachTree T₁ (⊥ : SimpleGraph Unit) r₁ ()
  let Xm : I₁ ⊕ Unit → Set V := Sum.elim X₁ (fun _ ↦ B)
  have hTm : Tm.IsTree := isTree_attachTree hT₁ hU r₁ ()
  let T' := attachTree T₂ Tm r₂ (.inr ())
  let X' : I₂ ⊕ (I₁ ⊕ Unit) → Set V := Sum.elim X₂ Xm
  have hT' : T'.IsTree := isTree_attachTree hT₂ hTm r₂ (.inr ())
  have hB : B.Finite ∧ B.ncard ≤ k + 1 := hr₁ ▸ hbags₁ r₁
  have hjoin : IsJoinNode hT' (.inr (.inr ())) X' (.inr (.inr ())) :=
    ⟨.inl r₂, .inr (.inl r₁), by simp, fun c ↦ by
      rw [attachTree_isChild_inr_inr hT₂ hTm r₂ (.inr ()) (.inr ()) (.inr ()) c]
      simp only [true_and, attachTree_isChild_unit hT₁ r₁, exists_eq_right, or_comm],
      hr₂.symm, hr₁.symm⟩
  have hnice : IsNiceBagTree T' X' (.inr (.inr ())) k := by
    refine ⟨hT', ?_, fun v ↦ (preconnected_induce_attachTree_iff ..).mpr ⟨hfib₂ v,
      (preconnected_induce_attachTree_iff ..).mpr ⟨hfib₁ v, Preconnected.of_subsingleton,
        fun _ ⟨⟨⟩, hvB⟩ ↦ ⟨show v ∈ X₁ r₁ by rw [hr₁]; exact hvB, hvB⟩⟩,
      fun ⟨t₂, ht₂⟩ ⟨xm, hxm⟩ ↦ ?_⟩, ?_⟩
    · rintro (t₂ | (t₁ | ⟨⟩)); exacts [hbags₂ t₂, hbags₁ t₁, hB]
    · have hvB : v ∈ B := by
        rcases xm with t₁ | ⟨⟩
        · exact hcross ⟨Set.mem_iUnion.mpr ⟨t₁, hxm⟩, Set.mem_iUnion.mpr ⟨t₂, ht₂⟩⟩
        · exact hxm
      exact ⟨show v ∈ X₂ r₂ by rw [hr₂]; exact hvB, hvB⟩
    · rintro (t₂ | (t₁ | ⟨⟩))
      · exact lift_isLeafOrNice Sum.inl Sum.inl_injective (fun _ ↦ rfl)
          (fun x c ↦ attachTree_isChild_inr_inl hT₂ hTm r₂ (.inr ()) (.inr ()) x c) (hnodes₂ t₂)
      · exact lift_isLeafOrNice (fun y : I₁ ↦ (Sum.inr (Sum.inl y) : I₂ ⊕ I₁ ⊕ Unit))
          (Sum.inr_injective.comp Sum.inl_injective) (fun _ ↦ rfl) (fun x c ↦ by
            rw [attachTree_isChild_inr_inr hT₂ hTm r₂ (.inr ()) (.inr ()) (.inl x) c]
            simp only [reduceCtorEq, false_and, or_false]
            exact ⟨fun ⟨w, hcw, hw⟩ ↦ let ⟨y, hwy, hy⟩ :=
                (attachTree_isChild_inr_inl hT₁ hU r₁ () () x w).mp hw
                ⟨y, hcw.trans (congrArg Sum.inr hwy), hy⟩,
              fun ⟨y, hcy, hy⟩ ↦ ⟨.inl y, hcy,
                (attachTree_isChild_inr_inl hT₁ hU r₁ () () x (.inl y)).mpr ⟨y, rfl, hy⟩⟩⟩)
          (hnodes₁ t₁)
      · exact .inr (.inr (.inr hjoin))
  refine ⟨I₂ ⊕ (I₁ ⊕ Unit), inferInstance, T', X', .inr (.inr ()), hT', hnice, hjoin, rfl, ?_,
    fun _ ⟨t₁, ht⟩ ↦ ⟨.inr (.inl t₁), ht⟩, fun _ ⟨t₂, ht⟩ ↦ ⟨.inl t₂, ht⟩⟩
  ext v; simp only [Set.mem_iUnion, Set.mem_union]; constructor
  · rintro ⟨t₂ | (t₁ | ⟨⟩), ht⟩; exacts [.inr ⟨t₂, ht⟩, .inl ⟨t₁, ht⟩, .inl ⟨r₁, hr₁.symm ▸ ht⟩]
  · rintro (⟨t₁, ht⟩ | ⟨t₂, ht⟩); exacts [⟨.inr (.inl t₁), ht⟩, ⟨.inl t₂, ht⟩]

private lemma hasNiceBagTree_join {k : ℕ} {B U₁ U₂ : Set V} {bags₁ bags₂ : Set (Set V)}
    (h₁ : HasNiceBagTree k B U₁ bags₁) (h₂ : HasNiceBagTree k B U₂ bags₂)
    (hcross : U₁ ∩ U₂ ⊆ B) : HasNiceBagTree k B (U₁ ∪ U₂) (bags₁ ∪ bags₂) := by
  obtain ⟨_, _, _, _, _, hN₁, hr₁, hU₁, hc₁⟩ := h₁
  obtain ⟨_, _, _, _, _, hN₂, hr₂, hU₂, hc₂⟩ := h₂
  obtain ⟨I', hF', T', X', r', _, hN', _, hr', hU', hs₁, hs₂⟩ :=
    niceBagTree_join_raw hN₁ hN₂ hr₁ hr₂ (hU₁.symm ▸ hU₂.symm ▸ hcross)
  exact ⟨I', hF', T', X', r', hN', hr', by rw [hU', hU₁, hU₂],
    Set.union_subset (hc₁.trans hs₁) (hc₂.trans hs₂)⟩

private lemma hasNiceBagTree_of_bag {B : Set V} {k : ℕ} (hBfin : B.Finite)
    (hBcard : B.ncard ≤ k + 1) : HasNiceBagTree k B B {B} := by
  have h0 : HasNiceBagTree k (∅ : Set V) ∅ ∅ :=
    ⟨Unit, inferInstance, ⊥, fun _ ↦ ∅, (), niceBagTree_empty k, rfl, by simp, Set.empty_subset _⟩
  obtain ⟨I, hF, T, X, r, hN, hXr, hU, _⟩ :=
    hasNiceBagTree_introduce h0 (Set.empty_subset B) hBfin hBcard (by simp)
  exact ⟨I, hF, T, X, r, hN, hXr, by simpa using hU, fun A hA ↦ ⟨r, hXr.trans hA.symm⟩⟩

private lemma exists_hasNiceBagTree_sector {I₀ : Type*} [Finite I₀] {G : SimpleGraph V}
    {T₀ : SimpleGraph I₀} {X₀ : I₀ → Set V} {k : ℕ}
    (hTD₀ : G.IsTreeDecompositionOfWidthLe T₀ X₀ k) (r₀ : I₀) (t : I₀) :
    HasNiceBagTree k (X₀ t) (⋃ s ∈ hTD₀.1.isTree.sector r₀ t, X₀ s)
      (X₀ '' hTD₀.1.isTree.sector r₀ t) := by
  classical
  let _ : Fintype I₀ := Fintype.ofFinite I₀
  let hT₀ := hTD₀.1.isTree
  suffices hstrong : ∀ n : ℕ, ∀ t : I₀, (hT₀.sector r₀ t).ncard = n →
      HasNiceBagTree k (X₀ t) (⋃ s ∈ hT₀.sector r₀ t, X₀ s) (X₀ '' hT₀.sector r₀ t) from
    hstrong (hT₀.sector r₀ t).ncard t rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hcard
    have child_step : ∀ c ∈ hT₀.children r₀ t, HasNiceBagTree k (X₀ t)
        (X₀ t ∪ ⋃ s ∈ hT₀.sector r₀ c, X₀ s) (X₀ '' hT₀.sector r₀ c) := fun c hc ↦ by
      have hss : hT₀.sector r₀ c ⊂ hT₀.sector r₀ t :=
        Set.ssubset_iff_subset_ne.mpr ⟨fun _ hx ↦ hT₀.isAncestor_trans hc.isAncestor hx,
          fun heq ↦ hT₀.notMem_sector_of_isChild hc (heq.symm ▸ hT₀.self_mem_sector r₀ t)⟩
      refine hasNiceBagTree_introduce (hasNiceBagTree_forget
        (ih _ (hcard ▸ Set.ncard_lt_ncard hss (Set.toFinite _)) c rfl)
        (B := X₀ c ∩ X₀ t) Set.inter_subset_left)
        Set.inter_subset_right (hTD₀.2 t).1 (hTD₀.2 t).2 ?_
      rw [Set.disjoint_left]; intro v ⟨hvt, hvnot⟩ hvU
      obtain ⟨s, hs, hvs⟩ := Set.mem_iUnion₂.mp hvU
      exact hvnot ⟨(hT₀.preconnected_induce_iff_forall_isPath_subset.mp
        (hTD₀.1.preconnected_fiber v)) hvs hvt (hT₀.uniquePath_isPath s t)
        (hT₀.mem_uniquePath_of_mem_sector_notMem_sector hs (hT₀.notMem_sector_of_isChild hc)), hvt⟩
    let seg (L : List I₀) : Set I₀ := insert t (⋃ c ∈ L, hT₀.sector r₀ c)
    have hfold : ∀ (L : List I₀), L.Nodup → (∀ c ∈ L, hT₀.IsChild r₀ t c) →
        HasNiceBagTree k (X₀ t) (⋃ s ∈ seg L, X₀ s) (X₀ '' seg L) := by
      intro L; induction L with
      | nil =>
        intro _ _; have hseg : seg [] = {t} := by simp [seg]
        rw [hseg, Set.biUnion_singleton, Set.image_singleton]
        exact hasNiceBagTree_of_bag (hTD₀.2 t).1 (hTD₀.2 t).2
      | cons c rest ihL =>
        intro hnd hall; obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        have hchc : hT₀.IsChild r₀ t c := hall c (List.mem_cons_self ..)
        have hseg : seg (c :: rest) = seg rest ∪ hT₀.sector r₀ c := by
          ext s; simp only [seg, Set.mem_union, Set.mem_insert_iff, Set.mem_iUnion, List.mem_cons,
            exists_prop]
          exact ⟨fun h ↦ h.elim (fun h ↦ .inl (.inl h)) fun ⟨c', hc', hs⟩ ↦
              hc'.elim (fun hc' ↦ .inr (hc' ▸ hs)) fun hc' ↦ .inl (.inr ⟨c', hc', hs⟩),
            fun h ↦ h.elim (fun h ↦ h.elim .inl fun ⟨c', hc', hs⟩ ↦ .inr ⟨c', .inr hc', hs⟩)
              fun hs ↦ .inr ⟨c, .inl rfl, hs⟩⟩
        have hj := hasNiceBagTree_join (ihL hnd' fun c' hc' ↦ hall c' (List.mem_cons_of_mem c hc'))
          (child_step c hchc) (by
            rintro v ⟨hva, hvb⟩; by_cases hvt : v ∈ X₀ t
            · exact hvt
            · obtain ⟨s₁, hs₁, hvs₁⟩ := Set.mem_iUnion₂.mp hva
              obtain ⟨c', hc'L, hs₁c⟩ : ∃ c' ∈ rest, s₁ ∈ hT₀.sector r₀ c' :=
                hs₁.elim (fun h ↦ (hvt (h ▸ hvs₁)).elim) (by simp [Set.mem_iUnion, exists_prop])
              obtain ⟨s₂, hs₂, hvs₂⟩ := Set.mem_iUnion₂.mp (hvb.resolve_left hvt)
              exact (hT₀.preconnected_induce_iff_forall_isPath_subset.mp
                (hTD₀.1.preconnected_fiber v)) hvs₁ hvs₂ (hT₀.uniquePath_isPath s₁ s₂)
                (hT₀.mem_uniquePath_of_isChild_ne (hall c' (List.mem_cons_of_mem c hc'L)) hchc
                  (fun h ↦ hnot (h ▸ hc'L)) hs₁c hs₂))
        have hU : (⋃ s ∈ seg rest, X₀ s) ∪ (X₀ t ∪ ⋃ s ∈ hT₀.sector r₀ c, X₀ s) =
            ⋃ s ∈ seg (c :: rest), X₀ s := by
          rw [hseg, Set.biUnion_union]; ext v; simp only [Set.mem_union]
          exact ⟨fun h ↦ h.elim .inl fun h2 ↦ h2.elim
            (fun ht ↦ .inl (Set.mem_biUnion (Set.mem_insert _ _) ht)) .inr,
            fun h ↦ h.elim .inl fun h2 ↦ .inr (.inr h2)⟩
        rwa [hU, ← Set.image_union, ← hseg] at hj
    have hL := hfold (hT₀.childrenFinset r₀ t).toList (Finset.nodup_toList _) fun c hc ↦
      hT₀.mem_childrenFinset_iff.mp (Finset.mem_toList.mp hc)
    rwa [show seg (hT₀.childrenFinset r₀ t).toList = hT₀.sector r₀ t by
      rw [hT₀.sector_eq_insert_biUnion_children r₀ t]; ext s
      simp [seg, hT₀.mem_childrenFinset_iff]] at hL

/-- **Kloks's Nice Tree Decomposition Theorem (unconditional, 1994)**: every width-`≤ k` tree
decomposition of `G` on a finite tree admits a nice tree decomposition of width `≤ k` on `Fin n`
(works unconditionally, including when `V` is empty or `k = 0`). -/
theorem IsTreeDecompositionOfWidthLe.exists_isNice {I₀ : Type*} [Finite I₀] {G : SimpleGraph V}
    {T₀ : SimpleGraph I₀} {X₀ : I₀ → Set V} {k : ℕ}
    (hTD₀ : G.IsTreeDecompositionOfWidthLe T₀ X₀ k) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (r : Fin n),
      G.IsNiceTreeDecomposition T X r ∧ G.IsTreeDecompositionOfWidthLe T X k := by
  obtain ⟨r₀⟩ := hTD₀.1.isTree.connected.nonempty
  obtain ⟨I₂, _, T₂, X₂, r₂, hN₂, hXr₂, hU₂, hcov₂⟩ :=
    hasNiceBagTree_forget (exists_hasNiceBagTree_sector hTD₀ r₀ r₀) (Set.empty_subset _)
  obtain ⟨I₃, _, T₃, X₃, r₃, _, hN₃, hjoin, hXr₃, hU₃, hsub₃, _⟩ :=
    niceBagTree_join_raw hN₂ (niceBagTree_empty (V := V) k) hXr₂ rfl (by simp)
  obtain ⟨hT₃, hbags₃, hfib₃, hnodes₃⟩ := hN₃
  have hTD₃ : G.IsTreeDecomposition T₃ X₃ :=
    ⟨hT₃, by rw [hU₃]; ext v; simpa [hU₂] using hTD₀.1.exists_mem_of_vertex v,
      fun u v hadj ↦ let ⟨s, hus, hvs⟩ := hTD₀.1.exists_bag_of_adj hadj
        let ⟨i₃, hi₃⟩ := hsub₃ (hcov₂ ⟨s, by simp, rfl⟩); ⟨i₃, hi₃.symm ▸ hus, hi₃.symm ▸ hvs⟩,
      hfib₃⟩
  have hnice₃ : G.IsNiceTreeDecomposition T₃ X₃ r₃ := ⟨hTD₃, hXr₃, fun t ↦ by
    by_cases htr : t = r₃
    · subst htr; exact .inr (.inr (.inr hjoin))
    · rcases hnodes₃ t with ⟨h0, hE⟩ | hi | hf | hj
      exacts [.inl ⟨htr, h0, hE⟩, .inr (.inl hi), .inr (.inr (.inl hf)), .inr (.inr (.inr hj))]⟩
  let _ : Fintype I₃ := Fintype.ofFinite I₃
  let e : T₃.comap (Fintype.equivFin I₃).symm ≃g T₃ :=
    { toEquiv := (Fintype.equivFin I₃).symm, map_rel_iff' := Iff.rfl }
  exact ⟨Fintype.card I₃, _, X₃ ∘ (Fintype.equivFin I₃).symm, e.symm r₃,
    hnice₃.comap_treeIso e, ⟨hTD₃.comap_treeIso e, fun t ↦ hbags₃ _⟩⟩

/-- Every graph satisfying `G.HasTreewidthLe k` admits a nice tree decomposition of width `≤ k`
on `Fin n`. -/
theorem HasTreewidthLe.exists_isNice {G : SimpleGraph V} {k : ℕ} (h : G.HasTreewidthLe k) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (r : Fin n),
      G.IsNiceTreeDecomposition T X r ∧ G.IsTreeDecompositionOfWidthLe T X k :=
  let ⟨_, _, _, hTD⟩ := h; hTD.exists_isNice

/-- Every finite simple graph `G` (including empty graphs) admits an optimal nice tree
decomposition of width `≤ G.treewidth` on `Fin n`. -/
theorem exists_isNice_treewidth [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (r : Fin n),
      G.IsNiceTreeDecomposition T X r ∧ G.IsTreeDecompositionOfWidthLe T X G.treewidth :=
  G.hasTreewidthLe_treewidth.exists_isNice
end KloksTheorem

/-! ### 6. Concrete Nontrivial Witnesses -/
section Witnesses
/-- Positive witness: `({0}, {1}, {2})` is a `1`-separation triple of `pathGraph 3`. -/
theorem pathGraph_three_isSeparationTriple :
    (pathGraph 3).IsSeparationTriple 1 ({0} : Set (Fin 3)) ({1} : Set (Fin 3))
      ({2} : Set (Fin 3)) := by
  refine isSeparationTriple_iff_of_finite.mpr ⟨by simp, by simp, by simp, by simp,
    by ext x; fin_cases x <;> simp, fun u v hu hv ↦ ?_⟩
  simp only [Set.mem_singleton_iff] at hu hv; subst hu hv; decide

/-- Negative witness: `completeGraph (Fin 2)` admits no `0`-separation triple separating `0` and
`1`. -/
theorem not_isSeparationTriple_completeGraph_fin2 :
    ¬ (completeGraph (Fin 2)).IsSeparationTriple 0 ({0} : Set (Fin 2)) ∅ ({1} : Set (Fin 2)) :=
  fun h ↦ h.not_adj rfl rfl (by decide)

/-- Positive witness: `(pathGraph 3, fun _ ↦ ∅, 1)` is a nice tree decomposition of
`⊥ : SimpleGraph Empty` rooted at `1` (join root with two base leaves `0` and `2`). -/
theorem isNiceTreeDecomposition_empty_pathGraph_three :
    (⊥ : SimpleGraph Empty).IsNiceTreeDecomposition (pathGraph 3) (fun _ ↦ ∅) (1 : Fin 3) := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have hTD : (⊥ : SimpleGraph Empty).IsTreeDecomposition (pathGraph 3) (fun _ ↦ ∅) :=
    ⟨hT, by ext v; exact Empty.elim v, fun u ↦ Empty.elim u, fun v ↦ Empty.elim v⟩
  have hch : ∀ {i : Fin 3}, (pathGraph 3).Adj 1 i → hT.IsChild 1 1 i := fun hadj ↦
    hT.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, by rw [dist_self]; exact dist_eq_one_iff_adj.mpr hadj⟩
  have hch10 : hT.IsChild 1 1 0 := hch (by decide)
  have hch12 : hT.IsChild 1 1 2 := hch (by decide)
  refine ⟨hTD, rfl, fun t ↦ ?_⟩
  fin_cases t
  · refine .inl ⟨by decide, fun c hc ↦ ?_, rfl⟩
    have ha := hc.adj; fin_cases c
    exacts [hc.ne rfl, hc.ne_root rfl, absurd ha (by decide)]
  · exact .inr (.inr (.inr ⟨0, 2, by decide,
      fun c ↦ by fin_cases c <;> simp [hch10, hch12, hT.isChild_def], rfl, rfl⟩))
  · refine .inl ⟨by decide, fun c hc ↦ ?_, rfl⟩
    have ha := hc.adj; fin_cases c
    exacts [absurd ha (by decide), hc.ne_root rfl, hc.ne rfl]

/-- Negative witness: the trivial `Fin 1` single-bag decomposition of `completeGraph (Fin 2)` is
not nice (its root bag `Set.univ` is nonempty). -/
theorem not_isNiceTreeDecomposition_trivial_fin2 :
    ¬ (completeGraph (Fin 2)).IsNiceTreeDecomposition (⊥ : SimpleGraph (Fin 1))
      (fun _ ↦ Set.univ) 0 := fun h ↦ by
  exact (h.bag_root_eq_empty ▸ Set.mem_univ (0 : Fin 2) : (0 : Fin 2) ∈ (∅ : Set (Fin 2)))

/-- Positive witness for Kloks's theorem: `pathGraph 3` admits a nice width-`1` tree
decomposition. -/
theorem exists_isNice_treewidth_pathGraph_three :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set (Fin 3)) (r : Fin n),
      (pathGraph 3).IsNiceTreeDecomposition T X r ∧
      (pathGraph 3).IsTreeDecompositionOfWidthLe T X 1 :=
  (treewidth_le_iff_hasTreewidthLe.mp (by rw [treewidth_pathGraph_three])).exists_isNice

/-- Positive witness: for `completeGraph (Fin 2)` decomposed along `pathGraph 3` with bags
`{0}, {0, 1}, ∅`, the `belowBagSet` at root `2` equals `Set.univ`. -/
theorem belowBagSet_witness_pathGraph_three :
    let hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
    let X : Fin 3 → Set (Fin 2) := ![{0}, {0, 1}, ∅]
    belowBagSet hT 2 X 2 = Set.univ := by
  intro hT X
  have hTD : (completeGraph (Fin 2)).IsTreeDecomposition (pathGraph 3) X := by
    refine ⟨hT, by ext v; simpa using ⟨(1 : Fin 3), by fin_cases v <;> simp [X]⟩,
      fun u v _ ↦ ⟨1, by fin_cases u <;> simp [X], by fin_cases v <;> simp [X]⟩, fun v ↦ ?_⟩
    fin_cases v
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      have h01 : ((pathGraph 3).induce {t : Fin 3 | (0 : Fin 2) ∈ X t}).Adj
          ⟨0, by simp [X]⟩ ⟨1, by simp [X]⟩ := by decide
      fin_cases a <;> fin_cases b <;> simp [X] at ha hb
      exacts [.refl _, h01.reachable, h01.symm.reachable, .refl _]
    · rintro ⟨a, ha⟩ ⟨b, hb⟩; fin_cases a <;> fin_cases b <;> simp [X] at ha hb; exact .refl _
  exact hTD.belowBagSet_root_of_bag_eq_empty (by simp [X])
end Witnesses
end SimpleGraph
