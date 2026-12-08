module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.GraphMinor.NearEmbedding
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Arbitrary-Index Treewidth and Canonical Tight Distinct Tree Decompositions

Under standard Lean axioms, infrastructure for arbitrary-index treewidth, graph separations,
oriented edge-separations
in trees, canonical ($\mathrm{Aut}(G)$- and $\Gamma$-equivariant) tight distinct tree
decompositions, and the unconditional Helly upper bound $\mathrm{endSize}(\omega) \le k + 1$ for
graphs of bounded treewidth $k$ on canonical `SimpleGraph` carriers.

## Main declarations

* `SimpleGraph.HasBoundedTreewidth`, `SimpleGraph.HasFiniteTreewidth`,
  `SimpleGraph.HasBoundedTreewidth.hasFiniteTreewidth`, `SimpleGraph.HasBoundedTreewidth.mono`,
  `SimpleGraph.HasBoundedTreewidth.anti`, `SimpleGraph.IsTreeDecompositionOfWidthLe.hasAdhesionLe`,
  `SimpleGraph.IsMinor.hasBoundedTreewidth`, `SimpleGraph.IsMinor.hasFiniteTreewidth`,
  `SimpleGraph.Iso.hasBoundedTreewidth_iff`, `SimpleGraph.Iso.hasFiniteTreewidth_iff`,
  `SimpleGraph.HasBoundedTreewidth.induce`, `SimpleGraph.hasBoundedTreewidth_iff_hasTreewidthLe`,
  `SimpleGraph.hasFiniteTreewidth_of_finite`, `SimpleGraph.isTree_hasse_int`,
  `SimpleGraph.isTreeDecompositionOfWidthLe_one_hasse_int`,
  `SimpleGraph.hasBoundedTreewidth_one_hasse_int`, `SimpleGraph.hasFiniteTreewidth_hasse_int`,
  `SimpleGraph.not_hasFiniteTreewidth_top_nat`
* `SimpleGraph.IsSeparation`, `SimpleGraph.IsSeparation.symm`,
  `SimpleGraph.IsSeparation.exists_mem_inter_of_walk`, `SimpleGraph.isSeparation_bot_fin2`,
  `SimpleGraph.not_isSeparation_completeGraph_fin2`, `SimpleGraph.treeSide`,
  `SimpleGraph.self_mem_treeSide`, `SimpleGraph.IsTree.notMem_treeSide`,
  `SimpleGraph.IsTree.treeSide_union_eq_univ`, `SimpleGraph.IsTree.disjoint_treeSide`,
  `SimpleGraph.edgeSep`, `SimpleGraph.IsTreeDecomposition.edgeSep_inter_eq`,
  `SimpleGraph.IsTreeDecomposition.isSeparation_edgeSep`
* `SimpleGraph.IsCanonicalTreeDecompositionFor`, `SimpleGraph.IsCanonicalTreeDecomposition`,
  `SimpleGraph.IsCanonicalTreeDecomposition.isCanonicalFor`, `SimpleGraph.IsTightSeparation`,
  `SimpleGraph.IsTightSeparation.symm`,
  `SimpleGraph.not_isTightSeparation_univ_completeGraph_fin2`,
  `SimpleGraph.HasTightEdgeSeparations`, `SimpleGraph.HasDistinctEdgeSeparations`,
  `SimpleGraph.HasCanonicalBoundedTreeDecomposition`,
  `SimpleGraph.HasCanonicalBoundedTreeDecomposition.hasFiniteTreewidth`
* `SimpleGraph.Walk.IsPath.exists_adj_mem_notMem`,
  `SimpleGraph.IsTreeDecomposition.bagFiber_inter_nonempty_of_rayEquiv`,
  `SimpleGraph.IsTreeDecompositionOfWidthLe.endSize_le`,
  `SimpleGraph.HasBoundedTreewidth.endSize_le`, `SimpleGraph.HasFiniteTreewidth.exists_endSize_le`,
  `SimpleGraph.HasFiniteTreewidth.forall_isThin`, `SimpleGraph.isThin_hasse_int`,
  `SimpleGraph.exists_isThin_hasse_int`, `SimpleGraph.isCanonicalTreeDecomposition_trivial`,
  `SimpleGraph.hasCanonicalBoundedTreeDecomposition_of_finite`,
  `SimpleGraph.hasCanonicalBoundedTreeDecomposition_hasse_int`,
  `SimpleGraph.not_hasCanonicalBoundedTreeDecomposition_top_nat`
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 3. Arbitrary-Index Treewidth and Canonical Tight Distinct Tree Decompositions -/

section ArbitraryIndexTreewidth

variable {V W : Type u}

/-- A simple graph $G$ on $V$ has *arbitrary-index treewidth at most $k$* if it admits a
width-`≤ k` tree decomposition indexed by some `I : Type u`. -/
def HasBoundedTreewidth (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V), G.IsTreeDecompositionOfWidthLe T X k

/-- Unfolding characterization of `SimpleGraph.HasBoundedTreewidth`. -/
@[simp, grind =] lemma hasBoundedTreewidth_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasBoundedTreewidth k ↔
      ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
        G.IsTreeDecompositionOfWidthLe T X k := Iff.rfl

/-- A simple graph $G$ on $V$ has *finite treewidth* if `G.HasBoundedTreewidth k` for some $k$. -/
def HasFiniteTreewidth (G : SimpleGraph V) : Prop := ∃ k : ℕ, G.HasBoundedTreewidth k

/-- Unfolding characterization of `SimpleGraph.HasFiniteTreewidth`. -/
@[simp, grind =] lemma hasFiniteTreewidth_iff {G : SimpleGraph V} :
    G.HasFiniteTreewidth ↔ ∃ k : ℕ, G.HasBoundedTreewidth k := Iff.rfl

/-- Every bounded-treewidth graph has finite treewidth. -/
theorem HasBoundedTreewidth.hasFiniteTreewidth {G : SimpleGraph V} {k : ℕ}
    (h : G.HasBoundedTreewidth k) : G.HasFiniteTreewidth := ⟨k, h⟩

/-- Monotonicity of `SimpleGraph.HasBoundedTreewidth` in the width bound $k$. -/
theorem HasBoundedTreewidth.mono {G : SimpleGraph V} {k k' : ℕ}
    (h : G.HasBoundedTreewidth k) (hle : k ≤ k') : G.HasBoundedTreewidth k' :=
  let ⟨I, T, X, hTD, hbags⟩ := h
  ⟨I, T, X, hTD, fun t ↦ ⟨(hbags t).1, (hbags t).2.trans (Nat.add_le_add_right hle 1)⟩⟩

/-- Subgraph antitonicity of `SimpleGraph.HasBoundedTreewidth`. -/
theorem HasBoundedTreewidth.anti {H G : SimpleGraph V} (hle : H ≤ G) {k : ℕ}
    (h : G.HasBoundedTreewidth k) : H.HasBoundedTreewidth k :=
  let ⟨I, T, X, hTD, hbags⟩ := h; ⟨I, T, X, hTD.anti hle, hbags⟩

/-- Every tree decomposition of width at most $k$ has adhesion at most $k + 1$. -/
theorem IsTreeDecompositionOfWidthLe.hasAdhesionLe {I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {k : ℕ} (h : G.IsTreeDecompositionOfWidthLe T X k) :
    HasAdhesionLe T X (k + 1) :=
  fun _ _ _ ↦ ⟨(h.2 _).1.subset Set.inter_subset_left,
    (Set.ncard_le_ncard Set.inter_subset_left (h.2 _).1).trans (h.2 _).2⟩

/-- Minor monotonicity of `SimpleGraph.HasBoundedTreewidth`. -/
theorem IsMinor.hasBoundedTreewidth {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsMinor H G) {k : ℕ} (hG : G.HasBoundedTreewidth k) : H.HasBoundedTreewidth k := by
  classical
  rcases (isMinor_iff _ _).mp h with ⟨B, hB⟩; rcases hG with ⟨I, T, X, hTD, hbags⟩
  let Y : I → Set W := fun t ↦ {w : W | (X t ∩ B w).Nonempty}
  refine ⟨I, T, Y,
    ⟨hTD.isTree, ?_, ?_, fun w ↦ (hTD.connected_bagFiber (hB.connected w)).preconnected⟩,
    fun t ↦ ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Y, Set.mem_ofPred_eq]
    exact hTD.bagFiber_nonempty (hB.nonempty w)
  · intro u v hadj; obtain ⟨t, htu, htv⟩ := hTD.bagFiber_inter_nonempty (.inr (hB.exists_adj hadj))
    exact ⟨t, htu, htv⟩
  · have hfinX := (hbags t).1
    let pick : W → V := fun w ↦ if hw : (X t ∩ B w).Nonempty then hw.some else (hB.nonempty w).some
    have hpick {w : W} (hw : (X t ∩ B w).Nonempty) : pick w = hw.some :=
      dite_eq_left_of_eq_true (eq_true hw)
    have hmaps : ∀ w ∈ Y t, pick w ∈ X t := fun w hw ↦ hpick hw ▸ hw.some_mem.1
    have hinj : Set.InjOn pick (Y t) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) (hpick hw₁ ▸ hw₁.some_mem.2)
        (heq ▸ hpick hw₂ ▸ hw₂.some_mem.2)
    exact ⟨(hfinX.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj,
      (Set.ncard_le_ncard_of_injOn pick hmaps hinj hfinX).trans (hbags t).2⟩

/-- Minor monotonicity of `SimpleGraph.HasFiniteTreewidth`. -/
theorem IsMinor.hasFiniteTreewidth {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsMinor H G) (hG : G.HasFiniteTreewidth) : H.HasFiniteTreewidth :=
  let ⟨k, hk⟩ := hG; ⟨k, h.hasBoundedTreewidth hk⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasBoundedTreewidth`. -/
theorem Iso.hasBoundedTreewidth_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.HasBoundedTreewidth k ↔ H.HasBoundedTreewidth k :=
  ⟨fun h ↦ (IsMinor.of_injective_of_adj e.symm.injective
      (fun _ _ hadj ↦ e.symm.map_rel_iff.mpr hadj)).hasBoundedTreewidth h,
    fun h ↦ (IsMinor.of_injective_of_adj e.injective
      (fun _ _ hadj ↦ e.map_rel_iff.mpr hadj)).hasBoundedTreewidth h⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasFiniteTreewidth`. -/
theorem Iso.hasFiniteTreewidth_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.HasFiniteTreewidth ↔ H.HasFiniteTreewidth :=
  exists_congr (e.hasBoundedTreewidth_iff)

/-- Induced-subgraph monotonicity of `SimpleGraph.HasBoundedTreewidth`. -/
theorem HasBoundedTreewidth.induce {G : SimpleGraph V} {k : ℕ}
    (h : G.HasBoundedTreewidth k) (s : Set V) : (G.induce s).HasBoundedTreewidth k :=
  (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ hadj ↦ hadj).hasBoundedTreewidth h

/-- On a finite vertex type $V$, `HasBoundedTreewidth` coincides with finite-index `HasTreewidthLe`
via finite convex-hull pruning. -/
theorem hasBoundedTreewidth_iff_hasTreewidthLe [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.HasBoundedTreewidth k ↔ G.HasTreewidthLe k := by
  constructor
  · rintro ⟨I, T, X, hTD, hbags⟩
    by_cases hemp : IsEmpty V
    · exact ⟨1, ⊥, fun _ ↦ Set.univ, G.isTreeDecomposition_trivial,
        fun _ ↦ ⟨Set.toFinite _, by simp [Set.eq_empty_of_isEmpty]⟩⟩
    · classical
      obtain ⟨v₀⟩ := not_isEmpty_iff.mp hemp
      let vBag : V → I := fun v ↦ (hTD.exists_mem_of_vertex v).choose
      let eBag : {p : V × V // G.Adj p.1 p.2} → I := fun p ↦ (hTD.exists_bag_of_adj p.2).choose
      let W₀ : Set I := Set.range vBag ∪ Set.range eBag
      have hW₀_fin : W₀.Finite := (Set.finite_range vBag).union (Set.finite_range eBag)
      let pOf (a b : I) : T.Walk a b := (hTD.isTree.existsUnique_path a b).choose
      let S : Set I := ⋃ a ∈ W₀, ⋃ b ∈ W₀, {z : I | z ∈ (pOf a b).support}
      have hS_fin : S.Finite :=
        hW₀_fin.biUnion fun _ _ ↦ hW₀_fin.biUnion fun _ _ ↦ List.finite_toSet _
      have hW₀_sub : W₀ ⊆ S := fun a ha ↦
        Set.mem_biUnion ha (Set.mem_biUnion ha (Walk.start_mem_support _))
      have hr₀ : vBag v₀ ∈ W₀ := Or.inl ⟨v₀, rfl⟩
      have reach_left : ∀ {a b x : I} (ha : a ∈ W₀) (hb : b ∈ W₀) (hx : x ∈ (pOf a b).support),
          (T.induce S).Reachable ⟨a, hW₀_sub ha⟩
            ⟨x, Set.mem_biUnion ha (Set.mem_biUnion hb hx)⟩ := fun ha hb hx ↦
        ⟨((pOf _ _).takeUntil _ hx).induce S fun _ hz ↦
          Set.mem_biUnion ha (Set.mem_biUnion hb (Walk.support_takeUntil_subset_support _ _ hz))⟩
      have hConnS : (T.induce S).Connected := by
        refine (connected_iff _).mpr ⟨?_, ⟨⟨vBag v₀, hW₀_sub hr₀⟩⟩⟩
        suffices hall : ∀ s : S, (T.induce S).Reachable ⟨vBag v₀, hW₀_sub hr₀⟩ s from
          fun s₁ s₂ ↦ (hall s₁).symm.trans (hall s₂)
        rintro ⟨x, hxS⟩; obtain ⟨a, ha, hx₁⟩ := Set.mem_iUnion₂.mp hxS
        obtain ⟨b, hb, hxp⟩ := Set.mem_iUnion₂.mp hx₁
        exact (reach_left hr₀ ha (Walk.end_mem_support _)).trans (reach_left ha hb hxp)
      have hTreeS : (T.induce S).IsTree := ⟨hConnS, hTD.isTree.isAcyclic.induce S⟩
      have hTDS : G.IsTreeDecompositionOfWidthLe (T.induce S) (fun s : S ↦ X s.1) k := by
        refine ⟨⟨hTreeS, ?_, ?_, ?_⟩, fun s ↦ hbags s.1⟩
        · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          exact ⟨⟨vBag v, hW₀_sub (.inl ⟨v, rfl⟩)⟩, (hTD.exists_mem_of_vertex v).choose_spec⟩
        · intro u w hadj
          exact ⟨⟨eBag ⟨(u, w), hadj⟩, hW₀_sub (.inr ⟨⟨(u, w), hadj⟩, rfl⟩)⟩,
            (hTD.exists_bag_of_adj hadj).choose_spec⟩
        · intro v; rw [hTreeS.preconnected_induce_iff_forall_isPath_subset]
          intro x y hx hy p hp z hz
          have hz' : z.1 ∈ (p.map (Embedding.induce S (G := T)).toHom).support := by
            rw [Walk.support_map]; exact List.mem_map_of_mem hz
          exact (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
            (hTD.preconnected_fiber v)) hx hy (hp.map Subtype.val_injective) hz'
      have : Finite S := hS_fin.to_subtype; exact HasTreewidthLe.of_finite hTDS
  · rintro ⟨n, T, X, hTD, hbags⟩
    exact ⟨ULift.{u} (Fin n), T.comap Equiv.ulift, X ∘ Equiv.ulift,
      hTD.comap_treeIso { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl },
      fun t ↦ hbags t.down⟩

/-- Every simple graph on a finite vertex type has finite treewidth. -/
theorem hasFiniteTreewidth_of_finite [Finite V] (G : SimpleGraph V) : G.HasFiniteTreewidth :=
  ⟨Nat.card V - 1,
    (hasBoundedTreewidth_iff_hasTreewidthLe G _).mpr G.hasTreewidthLe_natCard_sub_one⟩

/-- The unit-interval bag family $n \mapsto \{n, n + 1\}$ is a width-`1` tree decomposition of
`SimpleGraph.hasse ℤ`. -/
theorem isTreeDecompositionOfWidthLe_one_hasse_int :
    (hasse ℤ).IsTreeDecompositionOfWidthLe (hasse ℤ) (fun n : ℤ ↦ {n, n + 1}) 1 := by
  refine ⟨⟨isTree_hasse_int, ?_, ?_, ?_⟩, fun n ↦
    ⟨(Set.finite_singleton (n + 1)).insert n, (Set.ncard_insert_le n {n + 1}).trans (by simp)⟩⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨v, Set.mem_insert v _⟩
  · intro u v hadj; rcases adj_hasse_int_iff.mp hadj with rfl | rfl
    · exact ⟨u, Set.mem_insert u _, Set.mem_insert_of_mem _ rfl⟩
    · exact ⟨v, Set.mem_insert_of_mem _ rfl, Set.mem_insert v _⟩
  · intro v ⟨a, ha⟩ ⟨b, hb⟩
    have hmem : ∀ {x : ℤ}, v ∈ ({x, x + 1} : Set ℤ) → x = v ∨ x = v - 1 := fun hx ↦
      hx.elim (fun h ↦ .inl h.symm) fun h ↦ .inr (by have := Set.mem_singleton_iff.mp h; omega)
    have hadj : ((hasse ℤ).induce {t : ℤ | v ∈ ({t, t + 1} : Set ℤ)}).Adj
        ⟨v - 1, Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (by omega))⟩
        ⟨v, Set.mem_insert v _⟩ := adj_hasse_int_iff.mpr (.inl (by dsimp; omega))
    rcases hmem ha with rfl | rfl <;> rcases hmem hb with rfl | rfl
    · exact .refl _
    · exact hadj.symm.reachable
    · exact hadj.reachable
    · exact .refl _

/-- Positive infinite witness: `SimpleGraph.hasse ℤ` has arbitrary-index treewidth at most $1$. -/
theorem hasBoundedTreewidth_one_hasse_int : (hasse ℤ).HasBoundedTreewidth 1 :=
  ⟨ℤ, hasse ℤ, fun n ↦ {n, n + 1}, isTreeDecompositionOfWidthLe_one_hasse_int⟩

/-- Positive infinite witness: `SimpleGraph.hasse ℤ` has finite treewidth. -/
theorem hasFiniteTreewidth_hasse_int : (hasse ℤ).HasFiniteTreewidth :=
  hasBoundedTreewidth_one_hasse_int.hasFiniteTreewidth

/-- Negative witness: $K_{\mathbb{N}}$ does not have finite treewidth. -/
theorem not_hasFiniteTreewidth_top_nat : ¬ (⊤ : SimpleGraph ℕ).HasFiniteTreewidth := by
  rintro ⟨k, hk⟩
  have hbw : (completeGraph (Fin (k + 2))).HasBoundedTreewidth k :=
    (isMinor_top_nat_of_finite (completeGraph (Fin (k + 2)))).hasBoundedTreewidth hk
  rw [hasBoundedTreewidth_iff_hasTreewidthLe, ← treewidth_le_iff_hasTreewidthLe,
    treewidth_completeGraph_fin (k + 2)] at hbw; omega

end ArbitraryIndexTreewidth

section SeparationsAndCanonicalDecompositions

variable {V I : Type*}

/-- `(A, B)` is a *separation* of $G$ if $A \cup B = V$ and no edge joins $A \setminus B$ to
$B \setminus A$. -/
def IsSeparation (G : SimpleGraph V) (A B : Set V) : Prop :=
  A ∪ B = Set.univ ∧ ∀ ⦃u : V⦄, u ∈ A \ B → ∀ ⦃v : V⦄, v ∈ B \ A → ¬ G.Adj u v

/-- Unfolding characterization of `SimpleGraph.IsSeparation`. -/
@[simp, grind =] lemma isSeparation_iff {G : SimpleGraph V} {A B : Set V} :
    G.IsSeparation A B ↔
      A ∪ B = Set.univ ∧ ∀ ⦃u : V⦄, u ∈ A \ B → ∀ ⦃v : V⦄, v ∈ B \ A → ¬ G.Adj u v := Iff.rfl

/-- Symmetry of graph separations. -/
theorem IsSeparation.symm {G : SimpleGraph V} {A B : Set V} (h : G.IsSeparation A B) :
    G.IsSeparation B A := ⟨Set.union_comm A B ▸ h.1, fun _ hu _ hv hadj ↦ h.2 hv hu hadj.symm⟩

/-- Every walk from $A$ to $B$ meets the separator $A \cap B$. -/
theorem IsSeparation.exists_mem_inter_of_walk {G : SimpleGraph V} {A B : Set V}
    (h : G.IsSeparation A B) {u v : V} (hu : u ∈ A) (hv : v ∈ B) (p : G.Walk u v) :
    ∃ z ∈ p.support, z ∈ A ∩ B := by
  induction p with
  | @nil x => exact ⟨x, Walk.start_mem_support .nil, hu, hv⟩
  | @cons x y z hxy q ih =>
    by_cases hxB : x ∈ B
    · exact ⟨x, Walk.start_mem_support _, hu, hxB⟩
    · have hyA : y ∈ A := (show y ∈ A ∪ B from h.1.symm ▸ Set.mem_univ y).elim id fun hyB ↦ by
        by_contra hyA'; exact h.2 ⟨hu, hxB⟩ ⟨hyB, hyA'⟩ hxy
      obtain ⟨w, hwq, hwAB⟩ := ih hyA hv; exact ⟨w, List.mem_cons_of_mem x hwq, hwAB⟩

/-- Positive separation witness on `Fin 2`: `({0}, {1})` is a separation of the edgeless graph on
`Fin 2`. -/
theorem isSeparation_bot_fin2 :
    (⊥ : SimpleGraph (Fin 2)).IsSeparation ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) :=
  ⟨by ext x; fin_cases x <;> simp, fun _ _ _ _ hadj ↦ hadj⟩

/-- Negative separation witness on `Fin 2`: `({0}, {1})` is not a separation of
`completeGraph (Fin 2)`. -/
theorem not_isSeparation_completeGraph_fin2 :
    ¬ (completeGraph (Fin 2)).IsSeparation ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) :=
  fun h ↦ h.2 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (by decide)

/-- For a tree $T$ and oriented edge $(a, c)$, `treeSide T a c` is the component of $a$ in
$T - \{a, c\}$. -/
def treeSide (T : SimpleGraph I) (a c : I) : Set I :=
  {t : I | (T.deleteEdges {s(a, c)}).Reachable a t}

/-- Definitional expansion of `SimpleGraph.treeSide`. -/
lemma treeSide_def (T : SimpleGraph I) (a c : I) :
    treeSide T a c = {t : I | (T.deleteEdges {s(a, c)}).Reachable a t} := rfl

/-- Membership characterization for `SimpleGraph.treeSide`. -/
@[simp, grind =] lemma mem_treeSide_iff {T : SimpleGraph I} {a c t : I} :
    t ∈ treeSide T a c ↔ (T.deleteEdges {s(a, c)}).Reachable a t := Iff.rfl

/-- The source endpoint $a$ lies in `treeSide T a c`. -/
theorem self_mem_treeSide (T : SimpleGraph I) (a c : I) : a ∈ treeSide T a c := .refl a

/-- In a tree $T$, if `T.Adj a c`, then $c \notin \mathrm{treeSide}(T, a, c)$. -/
theorem IsTree.notMem_treeSide {T : SimpleGraph I} (hT : T.IsTree) {a c : I} (hac : T.Adj a c) :
    c ∉ treeSide T a c := by
  classical
  rintro ⟨w⟩
  let w' : T.Walk a c := w.map (Hom.ofLE (deleteEdges_le _))
  have hnot : s(a, c) ∉ w'.edges := fun hm ↦ by
    rw [Walk.edges_map] at hm; obtain ⟨e, he, hmap⟩ := List.mem_map.mp hm
    induction e using Sym2.ind with
    | _ x y => exact (deleteEdges_adj.mp (w.adj_of_mem_edges he)).2 (by simpa using hmap)
  have h1 : w'.toPath.1 = hac.toWalk :=
    (hT.existsUnique_path a c).unique w'.toPath.2 (Walk.IsPath.cons .nil (by simp [hac.ne]))
  exact hnot (Walk.edges_toPath_subset_edges w' (by rw [h1]; simp))

/-- Deleting an edge $\{a, c\}$ of a tree $T$ partitions $I$ into `treeSide T a c` and
`treeSide T c a`. -/
theorem IsTree.treeSide_union_eq_univ {T : SimpleGraph I} (hT : T.IsTree) {a c : I}
    (hac : T.Adj a c) : treeSide T a c ∪ treeSide T c a = Set.univ := by
  ext t; simp only [Set.mem_union, mem_treeSide_iff, Set.mem_univ, iff_true]
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path a t
  by_cases hm : s(a, c) ∈ p.edges
  · right
    cases p with
    | nil => simp at hm
    | @cons _ w _ haw q =>
      have hw : w = c := by
        rcases List.mem_cons.mp hm with hhead | htail
        · rcases Sym2.eq_iff.mp hhead with ⟨-, rfl⟩ | ⟨haw', _⟩
          · rfl
          · exact (haw.ne haw').elim
        · exact ((List.nodup_cons.mp hp.support_nodup).1
            (Walk.fst_mem_support_of_mem_edges q htail)).elim
      subst hw
      exact reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun hca ↦
        (List.nodup_cons.mp hp.support_nodup).1
          (Walk.fst_mem_support_of_mem_edges q (Sym2.eq_swap ▸ hca))⟩
  · exact Or.inl (reachable_deleteEdges_iff_exists_walk.mpr ⟨p, hm⟩)

/-- In a tree $T$, `treeSide T a c` and `treeSide T c a` are disjoint whenever `T.Adj a c`. -/
theorem IsTree.disjoint_treeSide {T : SimpleGraph I} (hT : T.IsTree) {a c : I} (hac : T.Adj a c) :
    Disjoint (treeSide T a c) (treeSide T c a) := by
  rw [Set.disjoint_left]; intro t ht1 ht2; rw [mem_treeSide_iff] at ht1 ht2
  have hsym : T.deleteEdges {s(c, a)} = T.deleteEdges {s(a, c)} := by rw [Sym2.eq_swap]
  exact hT.notMem_treeSide hac (ht1.trans (hsym ▸ ht2).symm)

/-- The oriented *edge-separation* `edgeSep T X a c` induced by an oriented tree edge $(a, c)$. -/
def edgeSep (T : SimpleGraph I) (X : I → Set V) (a c : I) : Set V × Set V :=
  (⋃ t ∈ treeSide T a c, X t, ⋃ t ∈ treeSide T c a, X t)

/-- Definitional expansion of `SimpleGraph.edgeSep`. -/
lemma edgeSep_def (T : SimpleGraph I) (X : I → Set V) (a c : I) :
    edgeSep T X a c = (⋃ t ∈ treeSide T a c, X t, ⋃ t ∈ treeSide T c a, X t) := rfl

/-- First side of an oriented edge-separation `SimpleGraph.edgeSep`. -/
@[simp, grind =] lemma edgeSep_fst (T : SimpleGraph I) (X : I → Set V) (a c : I) :
    (edgeSep T X a c).1 = ⋃ t ∈ treeSide T a c, X t := rfl

/-- Second side of an oriented edge-separation `SimpleGraph.edgeSep`. -/
@[simp, grind =] lemma edgeSep_snd (T : SimpleGraph I) (X : I → Set V) (a c : I) :
    (edgeSep T X a c).2 = ⋃ t ∈ treeSide T c a, X t := rfl

/-- Reversing an oriented tree edge swaps the two sides of `SimpleGraph.edgeSep`. -/
lemma edgeSep_swap (T : SimpleGraph I) (X : I → Set V) (a c : I) :
    edgeSep T X c a = (edgeSep T X a c).swap := rfl

/-- In any tree decomposition `(T, X)`, the separator of `edgeSep T X a c` is $X(a) \cap X(c)$. -/
theorem IsTreeDecomposition.edgeSep_inter_eq {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {a c : I} (hac : T.Adj a c) :
    (edgeSep T X a c).1 ∩ (edgeSep T X a c).2 = X a ∩ X c := by
  ext v; simp only [Set.mem_inter_iff, edgeSep_fst, edgeSep_snd, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨⟨t₁, ht₁, hv₁⟩, ⟨t₂, ht₂, hv₂⟩⟩ ↦ ?_,
    fun ⟨hva, hvc⟩ ↦ ⟨⟨a, self_mem_treeSide T a c, hva⟩, ⟨c, self_mem_treeSide T c a, hvc⟩⟩⟩
  obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path t₁ t₂
  have hedge : s(a, c) ∈ p.edges := by
    by_contra hnot; rw [mem_treeSide_iff] at ht₁ ht₂
    have hsym : T.deleteEdges {s(c, a)} = T.deleteEdges {s(a, c)} := by rw [Sym2.eq_swap]
    exact hTD.isTree.notMem_treeSide hac
      ((ht₁.trans (reachable_deleteEdges_iff_exists_walk.mpr ⟨p, hnot⟩)).trans (hsym ▸ ht₂).symm)
  have hpc := hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber v)
  exact ⟨hpc hv₁ hv₂ hp (Walk.fst_mem_support_of_mem_edges p hedge),
    hpc hv₁ hv₂ hp (Walk.snd_mem_support_of_mem_edges p hedge)⟩

/-- In any tree decomposition `(T, X)`, every tree edge induces a graph separation. -/
theorem IsTreeDecomposition.isSeparation_edgeSep {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {a c : I} (hac : T.Adj a c) :
    G.IsSeparation (edgeSep T X a c).1 (edgeSep T X a c).2 := by
  refine ⟨?_, fun u ⟨_, huB⟩ v ⟨_, hvA⟩ hadj ↦ ?_⟩
  · ext v; simp only [Set.mem_union, edgeSep_fst, edgeSep_snd, Set.mem_iUnion, exists_prop,
      Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex v
    exact (show t ∈ treeSide T a c ∪ treeSide T c a from
      hTD.isTree.treeSide_union_eq_univ hac ▸ Set.mem_univ t).elim
      (fun h ↦ .inl ⟨t, h, ht⟩) (fun h ↦ .inr ⟨t, h, ht⟩)
  · obtain ⟨t, htu, htv⟩ := hTD.exists_bag_of_adj hadj
    exact (show t ∈ treeSide T a c ∪ treeSide T c a from
      hTD.isTree.treeSide_union_eq_univ hac ▸ Set.mem_univ t).elim
      (fun h ↦ hvA (Set.mem_biUnion h htv)) (fun h ↦ huB (Set.mem_biUnion h htu))

/-- A tree decomposition `(T, X)` of $G$ is *$\Gamma$-canonical* if $\Gamma$ acts isometrically on
$T$ and equivariantly on the bags $X$. -/
def IsCanonicalTreeDecompositionFor (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (Γ : Type*) [Group Γ] [MulAction Γ V] : Prop :=
  G.IsTreeDecomposition T X ∧
    ∃ (_ : MulAction Γ I), T.IsIsometricAction Γ ∧ ∀ (g : Γ) (t : I), X (g • t) = (g • ·) '' X t

/-- Unfolding characterization of `SimpleGraph.IsCanonicalTreeDecompositionFor`. -/
@[simp, grind =] lemma isCanonicalTreeDecompositionFor_iff {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {Γ : Type*} [Group Γ] [MulAction Γ V] :
    G.IsCanonicalTreeDecompositionFor T X Γ ↔
      G.IsTreeDecomposition T X ∧ ∃ (_ : MulAction Γ I), T.IsIsometricAction Γ ∧
        ∀ (g : Γ) (t : I), X (g • t) = (g • ·) '' X t := Iff.rfl

/-- A tree decomposition `(T, X)` of $G$ is *canonical* if it is $\mathrm{Aut}(G)$-canonical. -/
def IsCanonicalTreeDecomposition (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) : Prop :=
  G.IsCanonicalTreeDecompositionFor T X (G ≃g G)

/-- Unfolding characterization of `SimpleGraph.IsCanonicalTreeDecomposition`. -/
@[simp, grind =] lemma isCanonicalTreeDecomposition_iff {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} :
    G.IsCanonicalTreeDecomposition T X ↔ G.IsCanonicalTreeDecompositionFor T X (G ≃g G) := Iff.rfl

/-- Every canonical tree decomposition is $\Gamma$-canonical for every isometric action of
$\Gamma$. -/
theorem IsCanonicalTreeDecomposition.isCanonicalFor {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsCanonicalTreeDecomposition T X) (Γ : Type*) [Group Γ]
    [MulAction Γ V] [G.IsIsometricAction Γ] : G.IsCanonicalTreeDecompositionFor T X Γ := by
  obtain ⟨hTD, act, hiso, heq⟩ := h
  let _ : MulAction (G ≃g G) I := act; have : T.IsIsometricAction (G ≃g G) := hiso
  let actΓ : MulAction Γ I :=
    { smul g t := G.mulActionIso g • t
      one_smul t := by
        change G.mulActionIso 1 • t = t; rw [mulActionIso_one]; exact one_smul (G ≃g G) t
      mul_smul g₁ g₂ t := by
        change G.mulActionIso (g₁ * g₂) • t = G.mulActionIso g₁ • (G.mulActionIso g₂ • t)
        rw [mulActionIso_mul, ← RelIso.mul_def, mul_smul] }
  exact ⟨hTD, actΓ, ⟨fun g ↦ T.adj_smul (G.mulActionIso g) _ _⟩, fun g t ↦ heq (G.mulActionIso g) t⟩

/-- A separation `(A, B)` of $G$ is *tight* if $G - (A \cap B)$ has full connected components
contained in $A \setminus B$ and $B \setminus A$. -/
def IsTightSeparation (G : SimpleGraph V) (A B : Set V) : Prop :=
  G.IsSeparation A B ∧
    ∃ (C₁ C₂ : G.ComponentCompl (A ∩ B)), (C₁ : Set V) ⊆ A \ B ∧ (C₂ : Set V) ⊆ B \ A ∧
      (∀ s ∈ A ∩ B, ∃ u ∈ C₁, G.Adj s u) ∧ (∀ s ∈ A ∩ B, ∃ v ∈ C₂, G.Adj s v)

/-- Unfolding characterization of `SimpleGraph.IsTightSeparation`. -/
@[simp, grind =] lemma isTightSeparation_iff {G : SimpleGraph V} {A B : Set V} :
    G.IsTightSeparation A B ↔ G.IsSeparation A B ∧
      ∃ (C₁ C₂ : G.ComponentCompl (A ∩ B)), (C₁ : Set V) ⊆ A \ B ∧ (C₂ : Set V) ⊆ B \ A ∧
        (∀ s ∈ A ∩ B, ∃ u ∈ C₁, G.Adj s u) ∧ (∀ s ∈ A ∩ B, ∃ v ∈ C₂, G.Adj s v) := Iff.rfl

/-- Symmetry of tight separations. -/
theorem IsTightSeparation.symm {G : SimpleGraph V} {A B : Set V} (h : G.IsTightSeparation A B) :
    G.IsTightSeparation B A := by
  obtain ⟨hsep, C₁, C₂, h1, h2, hn1, hn2⟩ := h
  refine ⟨hsep.symm, ?_⟩; rw [Set.inter_comm]; exact ⟨C₂, C₁, h2, h1, hn2, hn1⟩

/-- Negative tight-separation witness on `Fin 2`: the trivial separation `(Set.univ, Set.univ)` of
`completeGraph (Fin 2)` is not tight. -/
theorem not_isTightSeparation_univ_completeGraph_fin2 :
    ¬ (completeGraph (Fin 2)).IsTightSeparation Set.univ Set.univ := by
  rintro ⟨-, C₁, -, -, -, hn₁, -⟩
  obtain ⟨u, hu, -⟩ := hn₁ 0 ⟨trivial, trivial⟩
  exact hu.1 ⟨trivial, trivial⟩

/-- `(T, X)` has *tight edge-separations* if every tree edge induces a tight separation of $G$. -/
def HasTightEdgeSeparations (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) : Prop :=
  ∀ ⦃a c : I⦄, T.Adj a c → G.IsTightSeparation (edgeSep T X a c).1 (edgeSep T X a c).2

/-- Unfolding characterization of `SimpleGraph.HasTightEdgeSeparations`. -/
@[simp, grind =] lemma hasTightEdgeSeparations_iff {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} : G.HasTightEdgeSeparations T X ↔
      ∀ ⦃a c : I⦄, T.Adj a c → G.IsTightSeparation (edgeSep T X a c).1 (edgeSep T X a c).2 :=
  Iff.rfl

/-- `(T, X)` has *distinct edge-separations* if distinct oriented edges induce distinct
`edgeSep T X a c`. -/
def HasDistinctEdgeSeparations (T : SimpleGraph I) (X : I → Set V) : Prop :=
  ∀ ⦃a₁ c₁ a₂ c₂ : I⦄, T.Adj a₁ c₁ → T.Adj a₂ c₂ →
    edgeSep T X a₁ c₁ = edgeSep T X a₂ c₂ → a₁ = a₂ ∧ c₁ = c₂

/-- Unfolding characterization of `SimpleGraph.HasDistinctEdgeSeparations`. -/
@[simp, grind =] lemma hasDistinctEdgeSeparations_iff {T : SimpleGraph I} {X : I → Set V} :
    HasDistinctEdgeSeparations T X ↔
      ∀ ⦃a₁ c₁ a₂ c₂ : I⦄, T.Adj a₁ c₁ → T.Adj a₂ c₂ →
        edgeSep T X a₁ c₁ = edgeSep T X a₂ c₂ → a₁ = a₂ ∧ c₁ = c₂ := Iff.rfl

/-- $G$ admits a *canonical bounded-width tree decomposition* with tight, distinct edge-separations
and uniformly bounded finite bag size. -/
def HasCanonicalBoundedTreeDecomposition {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
    G.IsCanonicalTreeDecomposition T X ∧ G.HasTightEdgeSeparations T X ∧
      HasDistinctEdgeSeparations T X ∧ ∃ k : ℕ, G.IsTreeDecompositionOfWidthLe T X k

/-- Unfolding characterization of `SimpleGraph.HasCanonicalBoundedTreeDecomposition`. -/
@[simp, grind =] lemma hasCanonicalBoundedTreeDecomposition_iff {V : Type u} {G : SimpleGraph V} :
    G.HasCanonicalBoundedTreeDecomposition ↔
      ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
        G.IsCanonicalTreeDecomposition T X ∧ G.HasTightEdgeSeparations T X ∧
          HasDistinctEdgeSeparations T X ∧ ∃ k : ℕ, G.IsTreeDecompositionOfWidthLe T X k := Iff.rfl

/-- Every canonical bounded-width tree decomposition witnesses `SimpleGraph.HasFiniteTreewidth`. -/
theorem HasCanonicalBoundedTreeDecomposition.hasFiniteTreewidth {V : Type u} {G : SimpleGraph V}
    (h : G.HasCanonicalBoundedTreeDecomposition) : G.HasFiniteTreewidth := by
  obtain ⟨I, T, X, -, -, -, k, hW⟩ := h; exact ⟨k, I, T, X, hW⟩

/-- Any simple path from `x ∈ S` to `y ∉ S` exits `S` along a first boundary edge `(a, c)` whose
remaining suffix `q` avoids `s(a, c)`. -/
theorem Walk.IsPath.exists_adj_mem_notMem {T : SimpleGraph I} {S : Set I} {x y : I}
    {p : T.Walk x y} (hp : p.IsPath) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ (a c : I) (_ : T.Adj a c) (q : T.Walk c y), a ∈ S ∧ c ∉ S ∧ s(a, c) ∉ q.edges := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons u w y huw q ih =>
    by_cases hw : w ∈ S
    · exact ih hp.of_cons hw hy
    · exact ⟨u, w, huw, q, hx, hw, fun hmem ↦
        (List.nodup_cons.mp hp.support_nodup).1 (Walk.fst_mem_support_of_mem_edges q hmem)⟩

/-- In any tree decomposition with finite adhesions, the bag fibers of equivalent rays intersect. -/
theorem IsTreeDecomposition.bagFiber_inter_nonempty_of_rayEquiv {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (hfin : ∀ ⦃a c : I⦄, T.Adj a c → (X a ∩ X c).Finite)
    {r₁ r₂ : G.Ray} (heq : G.RayEquiv r₁ r₂) :
    (bagFiber X (Set.range r₁.1) ∩ bagFiber X (Set.range r₂.1)).Nonempty := by
  by_contra hdisj
  let T₁ := bagFiber X (Set.range r₁.1); let T₂ := bagFiber X (Set.range r₂.1)
  have hinter : ∀ t ∈ T₁, t ∉ T₂ := fun t h1 h2 ↦ hdisj ⟨t, h1, h2⟩
  have hC₁ := hTD.connected_bagFiber r₁.connected_induce_range
  have hC₂ := hTD.connected_bagFiber r₂.connected_induce_range
  obtain ⟨⟨t₁, ht₁⟩⟩ := hC₁.nonempty; obtain ⟨⟨t₂, ht₂⟩⟩ := hC₂.nonempty
  obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path t₁ t₂
  obtain ⟨a, c, hac, q, ha, hc, hnot_q⟩ := hp.exists_adj_mem_notMem ht₁ (hinter t₂ · ht₂)
  have reach_avoid : ∀ {S : Set I} {u s x y : I} (hu : u ∈ S) (hs : s ∈ S),
      (T.induce S).Reachable ⟨u, hu⟩ ⟨s, hs⟩ → y ∉ S →
      (T.deleteEdges {s(x, y)}).Reachable u s := by
    intro S u s x y hu hs ⟨w⟩ hyS
    let ι : T.induce S →g T := { toFun := Subtype.val, map_rel' := id }
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨w.map ι, fun hm ↦ ?_⟩
    have hy_supp := Walk.snd_mem_support_of_mem_edges (w.map ι) hm
    rw [Walk.support_map] at hy_supp
    obtain ⟨⟨z, hz⟩, -, rfl⟩ := List.mem_map.mp hy_supp; exact hyS hz
  have hT₁_side : ∀ s ∈ T₁, s ∈ treeSide T a c :=
    fun s hs ↦ reach_avoid ha hs (hC₁.preconnected _ _) hc
  have hT₂_side : ∀ s ∈ T₂, s ∈ treeSide T c a := fun s hs ↦
    (reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun hm ↦ hnot_q (Sym2.eq_swap ▸ hm)⟩).trans
      (reach_avoid ht₂ hs (hC₂.preconnected _ _) (hinter a ha))
  have hSfin : ((edgeSep T X a c).1 ∩ (edgeSep T X a c).2).Finite := by
    rw [hTD.edgeSep_inter_eq hac]; exact hfin hac
  obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent hSfin
  obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent hSfin
  let m := max N₁ N₂
  obtain ⟨s₁, hs₁⟩ := hTD.exists_mem_of_vertex (r₁.1 m)
  obtain ⟨s₂, hs₂⟩ := hTD.exists_mem_of_vertex (r₂.1 m)
  obtain ⟨hn1, hc1⟩ := hN₁ m (le_max_left _ _)
  obtain ⟨hn2, hc2⟩ := heq hSfin ▸ hN₂ m (le_max_right _ _)
  obtain ⟨wG⟩ := ConnectedComponent.exact (hc1.trans hc2.symm)
  let ιG : G.induce ((edgeSep T X a c).1 ∩ (edgeSep T X a c).2)ᶜ →g G :=
    { toFun := Subtype.val, map_rel' := id }
  obtain ⟨z, hz_supp, hz_sep⟩ := (hTD.isSeparation_edgeSep hac).exists_mem_inter_of_walk
    (Set.mem_biUnion (hT₁_side s₁ ⟨r₁.1 m, hs₁, m, rfl⟩) hs₁)
    (Set.mem_biUnion (hT₂_side s₂ ⟨r₂.1 m, hs₂, m, rfl⟩) hs₂) (wG.map ιG)
  rw [Walk.support_map] at hz_supp
  obtain ⟨⟨z₀, hz₀⟩, -, rfl⟩ := List.mem_map.mp hz_supp; exact hz₀ hz_sep

/-- Unconditional Helly upper bound: in any width-`≤ k` tree decomposition, every end has size at
most $k + 1$. -/
theorem IsTreeDecompositionOfWidthLe.endSize_le {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {k : ℕ} (hD : G.IsTreeDecompositionOfWidthLe T X k) (ω : G.GraphEnd) :
    ω.endSize ≤ (k + 1 : ℕ) := by
  classical
  refine GraphEnd.endSize_le_iff.mpr fun R hR hdisj ↦ ?_
  by_contra! hlt
  obtain ⟨Fset, hFsub, hFcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have hFfin : Fset.Finite := Set.encard_ne_top_iff.mp (hFcard ▸ ENat.natCast_ne_top _)
  have : Finite Fset := hFfin.to_subtype
  obtain ⟨t₀, ht₀⟩ := hD.1.isTree.iInter_nonempty_of_preconnected
    (F := fun r : Fset ↦ bagFiber X (Set.range r.1.1))
    (fun r ↦ hD.1.preconnected_bagFiber r.1.connected_induce_range.preconnected)
    (fun r₁ r₂ ↦ hD.1.bagFiber_inter_nonempty_of_rayEquiv (fun _ _ hadj ↦ (hD.hasAdhesionLe hadj).1)
      (Ray.toEnd_eq_iff.mp ((hR r₁.1 (hFsub r₁.2)).trans (hR r₂.1 (hFsub r₂.2)).symm)))
  have hv_ex : ∀ r : Fset, ∃ v : X t₀, v.1 ∈ Set.range r.1.1 := fun r ↦
    let ⟨v, hvt₀, hvr⟩ := Set.mem_iInter.mp ht₀ r; ⟨⟨v, hvt₀⟩, hvr⟩
  choose pick hpick using hv_ex
  have hpinj : Function.Injective pick := fun r₁ r₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj (hFsub r₁.2) (hFsub r₂.2) (Subtype.coe_ne_coe.mpr hne))
      (hpick r₁) (heq ▸ hpick r₂)
  have : Finite (X t₀) := (hD.2 t₀).1.to_subtype
  have hcard : Nat.card Fset ≤ Nat.card (X t₀) := Nat.card_le_card_of_injective pick hpinj
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard
  have hFncard : Fset.ncard = k + 2 := Nat.cast_injective (hFfin.cast_ncard_eq.trans hFcard)
  have hXle := (hD.2 t₀).2; omega

/-- Every graph of bounded treewidth $k$ has all end sizes at most $k + 1$. -/
theorem HasBoundedTreewidth.endSize_le {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasBoundedTreewidth k) (ω : G.GraphEnd) : ω.endSize ≤ (k + 1 : ℕ) :=
  let ⟨_, _, _, hD⟩ := hG; hD.endSize_le ω

/-- Every graph of finite treewidth has a uniform positive integer bound on all end sizes. -/
theorem HasFiniteTreewidth.exists_endSize_le {V : Type u} {G : SimpleGraph V}
    (hG : G.HasFiniteTreewidth) : ∃ k : ℕ, 1 ≤ k ∧ ∀ ω : G.GraphEnd, ω.endSize ≤ k :=
  let ⟨k, hk⟩ := hG; ⟨k + 1, Nat.succ_pos k, hk.endSize_le⟩

/-- Every end of a graph of finite treewidth is thin. -/
theorem HasFiniteTreewidth.forall_isThin {V : Type u} {G : SimpleGraph V}
    (hG : G.HasFiniteTreewidth) (ω : G.GraphEnd) : ω.IsThin :=
  let ⟨k, _, hk⟩ := hG.exists_endSize_le; ne_top_of_le_ne_top (ENat.natCast_ne_top k) (hk ω)

/-- Positive thin-end witness: every end of `SimpleGraph.hasse ℤ` is thin. -/
theorem isThin_hasse_int (ω : (hasse ℤ).GraphEnd) : ω.IsThin :=
  hasFiniteTreewidth_hasse_int.forall_isThin ω

/-- Existence of a thin end in `SimpleGraph.hasse ℤ`. -/
theorem exists_isThin_hasse_int : ∃ ω : (hasse ℤ).GraphEnd, ω.IsThin :=
  ⟨hasseIntPosRay.toEnd, isThin_hasse_int _⟩

/-- The trivial one-bag tree decomposition of $G$ is canonical. -/
theorem isCanonicalTreeDecomposition_trivial {V : Type u} (G : SimpleGraph V) :
    G.IsCanonicalTreeDecomposition (⊥ : SimpleGraph (ULift.{u} (Fin 1))) (fun _ ↦ Set.univ) := by
  have hTD := G.isTreeDecomposition_trivial.comap_treeIso
    ({ toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl } :
      (⊥ : SimpleGraph (ULift.{u} (Fin 1))) ≃g (⊥ : SimpleGraph (Fin 1)))
  let act : MulAction (G ≃g G) (ULift.{u} (Fin 1)) :=
    { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  exact ⟨hTD, act, ⟨fun _ ↦ Iff.rfl⟩, fun f _ ↦ (Set.image_univ_of_surjective f.surjective).symm⟩

/-- Every finite simple graph admits a canonical bounded-width tree decomposition. -/
theorem hasCanonicalBoundedTreeDecomposition_of_finite {V : Type u} [Finite V]
    (G : SimpleGraph V) : G.HasCanonicalBoundedTreeDecomposition := by
  refine ⟨ULift.{u} (Fin 1), ⊥, fun _ ↦ Set.univ, isCanonicalTreeDecomposition_trivial G,
    fun _ _ h ↦ h.elim, fun _ _ _ _ h ↦ h.elim, Nat.card V,
    (isCanonicalTreeDecomposition_trivial G).1, fun _ ↦ ⟨Set.toFinite _, ?_⟩⟩
  rw [Set.ncard_univ]; exact Nat.le_succ _

private lemma treeSide_hasse_int_succ (n : ℤ) :
    treeSide (hasse ℤ) n (n + 1) = {m : ℤ | m ≤ n} ∧
      treeSide (hasse ℤ) (n + 1) n = {m : ℤ | n + 1 ≤ m} := by
  have hLk : ∀ k : ℕ, n - (k : ℤ) ∈ treeSide (hasse ℤ) n (n + 1) :=
    Nat.rec (by simp) fun k ih ↦ ih.trans (deleteEdges_adj.mpr
      ⟨adj_hasse_int_iff.mpr (.inr (by omega)), fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩).reachable
  have hRk : ∀ k : ℕ, n + 1 + (k : ℤ) ∈ treeSide (hasse ℤ) (n + 1) n :=
    Nat.rec (by simp) fun k ih ↦ ih.trans (deleteEdges_adj.mpr
      ⟨adj_hasse_int_iff.mpr (.inl (by omega)), fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩).reachable
  have hL (m : ℤ) (hm : m ≤ n) : m ∈ treeSide (hasse ℤ) n (n + 1) := by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hm)
    rw [show m = n - (k : ℤ) by omega]; exact hLk k
  have hR (m : ℤ) (hm : n + 1 ≤ m) : m ∈ treeSide (hasse ℤ) (n + 1) n := by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hm)
    rw [show m = n + 1 + (k : ℤ) by omega]; exact hRk k
  have hdisj := isTree_hasse_int.disjoint_treeSide
    (adj_hasse_int_iff.mpr (.inl rfl) : (hasse ℤ).Adj n (n + 1))
  refine ⟨Set.ext fun m ↦ ⟨fun hm ↦ ?_, hL m⟩, Set.ext fun m ↦ ⟨fun hm ↦ ?_, hR m⟩⟩
  · change m ≤ n; by_contra hgt; exact Set.disjoint_left.mp hdisj hm (hR m (by omega))
  · change n + 1 ≤ m; by_contra hlt; exact Set.disjoint_left.mp hdisj (hL m (by omega)) hm

private lemma edgeSep_hasse_int_succ (n : ℤ) :
    edgeSep (hasse ℤ) (fun k : ℤ ↦ {k, k + 1}) n (n + 1) =
      ({x : ℤ | x ≤ n + 1}, {x : ℤ | n + 1 ≤ x}) := by
  have ⟨hL, hR⟩ := treeSide_hasse_int_succ n
  refine Prod.ext (Set.ext fun x ↦ ?_) (Set.ext fun x ↦ ?_)
  · simp only [edgeSep_fst, hL, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_prop]
    exact ⟨fun ⟨k, hk, hx⟩ ↦ by rcases hx with rfl | rfl <;> omega, fun hx ↦
      (eq_or_lt_of_le hx).elim (fun h ↦ ⟨n, le_rfl, .inr h⟩) (fun h ↦ ⟨x, by omega, .inl rfl⟩)⟩
  · simp only [edgeSep_snd, hR, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_prop]
    exact ⟨fun ⟨k, hk, hx⟩ ↦ by rcases hx with rfl | rfl <;> omega, fun hx ↦ ⟨x, hx, .inl rfl⟩⟩

/-- Positive infinite witness: `SimpleGraph.hasse ℤ` admits a canonical bounded-width tree
decomposition with tight, distinct edge-separations. -/
theorem hasCanonicalBoundedTreeDecomposition_hasse_int :
    (hasse ℤ).HasCanonicalBoundedTreeDecomposition := by
  let X : ℤ → Set ℤ := fun k ↦ {k, k + 1}
  let step (f : hasse ℤ ≃g hasse ℤ) (n : ℤ) : ℤ := min (f n) (f (n + 1))
  have hX_inj : Function.Injective X := fun a b h ↦ by
    have ha : a ∈ X b := h ▸ Set.mem_insert a _
    have hb : b ∈ X a := h.symm ▸ Set.mem_insert b _
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb; omega
  have hbag : ∀ (f : hasse ℤ ≃g hasse ℤ) (n : ℤ), X (step f n) = f '' X n := fun f n ↦ by
    have hadj : (hasse ℤ).Adj (f n) (f (n + 1)) :=
      f.map_rel_iff.mpr (adj_hasse_int_iff.mpr (.inl rfl))
    change {step f n, step f n + 1} = f '' {n, n + 1}; rw [Set.image_pair]
    rcases adj_hasse_int_iff.mp hadj with h | h
    · rw [show step f n = f n by dsimp [step]; omega, h]
    · rw [show step f n = f (n + 1) by dsimp [step]; omega, h, Set.pair_comm]
  have hadj_iff : ∀ a b : ℤ, (hasse ℤ).Adj a b ↔ a ≠ b ∧ (X a ∩ X b).Nonempty := fun a b ↦ by
    rw [adj_hasse_int_iff]
    refine ⟨fun h ↦ ⟨by omega, h.elim
        (fun h ↦ ⟨b, h ▸ Set.mem_insert_of_mem _ rfl, Set.mem_insert _ _⟩)
        (fun h ↦ ⟨a, Set.mem_insert _ _, h ▸ Set.mem_insert_of_mem _ rfl⟩)⟩,
      fun ⟨hne, x, hxa, hxb⟩ ↦ ?_⟩
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hxa hxb; omega
  let act : MulAction (hasse ℤ ≃g hasse ℤ) ℤ :=
    { smul := step, one_smul n := by change min n (n + 1) = n; omega
      mul_smul f g n := hX_inj (by
        change X (step (f * g) n) = X (step f (step g n))
        rw [hbag (f * g) n, hbag f (step g n), hbag g n, ← Set.image_comp]; rfl) }
  have hiso : (hasse ℤ).IsIsometricAction (hasse ℤ ≃g hasse ℤ) := ⟨fun f {a b} ↦ by
    change (hasse ℤ).Adj (step f a) (step f b) ↔ (hasse ℤ).Adj a b
    rw [hadj_iff, hadj_iff, ← hX_inj.ne_iff, hbag, hbag,
      (Set.image_injective.mpr f.injective).ne_iff, hX_inj.ne_iff,
      ← Set.image_inter f.injective, Set.image_nonempty]⟩
  have htight_succ (n : ℤ) : (hasse ℤ).IsTightSeparation (edgeSep (hasse ℤ) X n (n + 1)).1
      (edgeSep (hasse ℤ) X n (n + 1)).2 := by
    refine ⟨isTreeDecompositionOfWidthLe_one_hasse_int.1.isSeparation_edgeSep
      (adj_hasse_int_iff.mpr (.inl rfl)), ?_⟩
    have hA : (edgeSep (hasse ℤ) X n (n + 1)).1 = {x : ℤ | x ≤ n + 1} :=
      congrArg Prod.fst (edgeSep_hasse_int_succ n)
    have hB : (edgeSep (hasse ℤ) X n (n + 1)).2 = {x : ℤ | n + 1 ≤ x} :=
      congrArg Prod.snd (edgeSep_hasse_int_succ n)
    set K : Set ℤ := (edgeSep (hasse ℤ) X n (n + 1)).1 ∩ (edgeSep (hasse ℤ) X n (n + 1)).2
    have hAB : K = {n + 1} := by
      dsimp only [K]; rw [hA, hB]; ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega
    have hnot1 : n ∉ K := by rw [hAB]; simp
    have hnot2 : n + 2 ∉ K := by rw [hAB]; simp only [Set.mem_singleton_iff]; omega
    have hcross : ∀ {u v : ℤ} (hu : u ∉ K) (hv : v ∉ K),
        (hasse ℤ).componentComplMk hu = (hasse ℤ).componentComplMk hv →
        min u v ≤ n + 1 → n + 1 ≤ max u v → False := fun hu hv hmk h1 h2 ↦ by
      obtain ⟨p⟩ := ConnectedComponent.exact hmk
      let ι : (hasse ℤ).induce Kᶜ →g hasse ℤ := { toFun := Subtype.val, map_rel' := id }
      have hhit := (p.map ι).mem_support_hasse_of_min_le_of_le_max h1 h2
      rw [Walk.support_map] at hhit
      obtain ⟨⟨z, hz⟩, -, rfl⟩ := List.mem_map.mp hhit; exact hz (hAB ▸ rfl)
    refine ⟨(hasse ℤ).componentComplMk hnot1, (hasse ℤ).componentComplMk hnot2, ?_, ?_, ?_, ?_⟩
    · intro x ⟨hx, hmk⟩; rw [hA, hB]
      have hne : x ≠ n + 1 := fun h ↦ hx (hAB ▸ h)
      have hlt : x < n + 1 := by by_contra hge; exact hcross hx hnot1 hmk (by omega) (by omega)
      exact ⟨show x ≤ n + 1 by omega, fun hge : n + 1 ≤ x ↦ by omega⟩
    · intro x ⟨hx, hmk⟩; rw [hA, hB]
      have hne : x ≠ n + 1 := fun h ↦ hx (hAB ▸ h)
      have hgt : n + 1 < x := by by_contra hle; exact hcross hx hnot2 hmk (by omega) (by omega)
      exact ⟨show n + 1 ≤ x by omega, fun hle : x ≤ n + 1 ↦ by omega⟩
    · intro s hs; rw [hAB] at hs; subst hs
      exact ⟨n, (hasse ℤ).componentComplMk_mem hnot1, adj_hasse_int_iff.mpr (.inr rfl)⟩
    · intro s hs; rw [hAB] at hs; subst hs
      exact ⟨n + 2, (hasse ℤ).componentComplMk_mem hnot2, adj_hasse_int_iff.mpr (.inl (by omega))⟩
  refine ⟨ℤ, hasse ℤ, X, ⟨isTreeDecompositionOfWidthLe_one_hasse_int.1, act, hiso, hbag⟩,
    fun a c hac ↦ (adj_hasse_int_iff.mp hac).elim (fun h ↦ h ▸ htight_succ a)
      (fun h ↦ h ▸ (htight_succ c).symm), ?_, 1, isTreeDecompositionOfWidthLe_one_hasse_int⟩
  intro a₁ c₁ a₂ c₂ h1 h2 heq
  have hno_flip (m n : ℤ) (h : ({x : ℤ | x ≤ m} : Set ℤ) = {x : ℤ | n ≤ x}) : False := by
    have hmem : max m n + 1 ∈ ({x : ℤ | n ≤ x} : Set ℤ) := show n ≤ max m n + 1 by omega
    rw [← h] at hmem; change max m n + 1 ≤ m at hmem; omega
  have hle_eq (m n : ℤ) (h : ({x : ℤ | x ≤ m} : Set ℤ) = {x : ℤ | x ≤ n}) : m = n := by
    have hm : m ∈ ({x : ℤ | x ≤ m} : Set ℤ) := show m ≤ m from le_rfl
    have hn : n ∈ ({x : ℤ | x ≤ n} : Set ℤ) := show n ≤ n from le_rfl
    rw [h] at hm; rw [← h] at hn; change m ≤ n at hm; change n ≤ m at hn; omega
  rcases adj_hasse_int_iff.mp h1 with rfl | rfl <;>
  rcases adj_hasse_int_iff.mp h2 with rfl | rfl
  · rw [edgeSep_hasse_int_succ, edgeSep_hasse_int_succ] at heq
    have := hle_eq _ _ (congrArg Prod.fst heq); exact ⟨by omega, by omega⟩
  · rw [edgeSep_hasse_int_succ, edgeSep_swap, edgeSep_hasse_int_succ] at heq
    exact (hno_flip _ _ (congrArg Prod.fst heq)).elim
  · rw [edgeSep_swap, edgeSep_hasse_int_succ, edgeSep_hasse_int_succ] at heq
    exact (hno_flip _ _ (congrArg Prod.fst heq).symm).elim
  · rw [edgeSep_swap, edgeSep_hasse_int_succ, edgeSep_swap, edgeSep_hasse_int_succ] at heq
    have := hle_eq _ _ (congrArg Prod.snd heq); exact ⟨by omega, by omega⟩

/-- Negative witness: $K_{\mathbb{N}}$ admits no canonical bounded-width tree decomposition. -/
theorem not_hasCanonicalBoundedTreeDecomposition_top_nat :
    ¬ (⊤ : SimpleGraph ℕ).HasCanonicalBoundedTreeDecomposition :=
  fun h ↦ not_hasFiniteTreewidth_top_nat h.hasFiniteTreewidth

end SeparationsAndCanonicalDecompositions

end SimpleGraph
