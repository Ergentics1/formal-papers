module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Domination Numbers and Leaf Bounds on Finite Trees

Reusable combinatorics (under standard Lean axioms) for graph domination numbers on stars, paths,
and finite trees (`SimpleGraph.IsTree`), covering neighborhood-complement degree bounds, exact
domination numbers for stars, claws, and path graphs, leaf-deletion invariance and degree updates
on finite trees, Ore's $2\gamma \le n$ bound, the degree-excess identity, the longest-path end
structure lemma, and the sharp $3\gamma \le n + n_1$ leaf-domination inequality with strict
improvement under twin leaves.

## Main declarations

- **Degree bounds via domination**:
  `SimpleGraph.isDominatingSet_insert_univ_sdiff_closedNeighborFinset`,
  `SimpleGraph.degree_add_dominationNumber_le_card`,
  `SimpleGraph.maxDegree_add_dominationNumber_le_card`.
- **Star, claw, and path domination numbers**:
  `SimpleGraph.dominationNumber_starGraph`, `SimpleGraph.dominationNumber_clawGraph`,
  `SimpleGraph.dominationNumber_pathGraph`, `SimpleGraph.card_leaves_pathGraph`.
- **Leaf deletion on finite graphs and trees**:
  `SimpleGraph.IsTree.isTree_deleteVertex_of_degree_eq_one`,
  `SimpleGraph.degree_deleteVertex_of_adj`, `SimpleGraph.degree_deleteVertex_of_not_adj`,
  `SimpleGraph.degree_deleteVertex_of_degree_eq_one`,
  `SimpleGraph.card_leaves_deleteVertex_of_degree_eq_one`,
  `SimpleGraph.dominationNumber_deleteVertex_le`,
  `SimpleGraph.le_dominationNumber_deleteVertex_add_one`,
  `SimpleGraph.dominationNumber_eq_dominationNumber_deleteVertex_of_two_leaf_neighbors`.
- **Ore's bound for trees**: `SimpleGraph.IsTree.two_mul_dominationNumber_le_card`.
- **Leaf-domination inequality and degree-excess identity**:
  `SimpleGraph.IsTree.sum_degree_sub_two_eq_card_leaves_sub_two`,
  `SimpleGraph.IsTree.exists_longestPath_ge_three_of_two_le_dominationNumber`,
  `SimpleGraph.IsTree.exists_end_of_longestPath`,
  `SimpleGraph.IsTree.three_mul_dominationNumber_le_card_add_card_leaves`,
  `SimpleGraph.IsTree.three_mul_dominationNumber_lt_of_exists_two_leaf_neighbors`.
- **Concrete witnesses**:
  `SimpleGraph.card_leaves_pathGraph_four`,
  `SimpleGraph.three_mul_dominationNumber_pathGraph_four`,
  `SimpleGraph.dominationNumber_pathGraph_six`, `SimpleGraph.dominationNumber_clawGraph_three`,
  `SimpleGraph.three_mul_dominationNumber_lt_clawGraph_three`,
  `SimpleGraph.sum_degree_sub_two_quartetTree`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Degree Bounds via Domination -/

section DegreeBounds

variable {V : Type*}

/-- For any vertex `v` of a finite graph `G`, inserting `v` into the complement of its closed
neighborhood produces a dominating set of `G`. -/
theorem isDominatingSet_insert_univ_sdiff_closedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    G.IsDominatingSet
      ((insert v (Finset.univ \ G.closedNeighborFinset v) : Finset V) : Set V) := by
  refine isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_
  rw [Finset.mem_coe, Finset.mem_insert, not_or] at hu
  have hmem : u ∈ G.closedNeighborFinset v := by
    by_contra hnot
    exact hu.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
  rw [mem_closedNeighborFinset] at hmem
  exact ⟨v, by simp, (hmem.resolve_left hu.1).symm⟩

/-- For any vertex `v` of a finite simple graph `G`, `G.degree v + G.dominationNumber ≤ |V|`. -/
theorem degree_add_dominationNumber_le_card [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    G.degree v + G.dominationNumber ≤ Fintype.card V := by
  classical
  have hdom := G.isDominatingSet_insert_univ_sdiff_closedNeighborFinset v
  have hle := G.dominationNumber_le_of_isDominatingSet hdom
  have hcl_eq : G.closedNeighborFinset v = insert v (G.neighborFinset v) := by
    ext w
    simp [mem_closedNeighborFinset]
  have hcl_card : (G.closedNeighborFinset v).card = G.degree v + 1 := by
    rw [hcl_eq, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)]
    convert congrArg (· + 1) (G.card_neighborFinset_eq_degree v)
  have hs_card : (insert v (Finset.univ \ G.closedNeighborFinset v)).card + G.degree v =
      Fintype.card V := by
    have hv_not : v ∉ Finset.univ \ G.closedNeighborFinset v := by simp
    have hsub : G.closedNeighborFinset v ⊆ Finset.univ := Finset.subset_univ _
    have hcl_le : (G.closedNeighborFinset v).card ≤ Fintype.card V :=
      (Finset.card_le_univ _).trans_eq Finset.card_univ
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_sdiff_of_subset hsub, Finset.card_univ]
    omega
  omega

/-- For every finite simple graph `G`, `G.maxDegree + G.dominationNumber ≤ |V|`. -/
theorem maxDegree_add_dominationNumber_le_card [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxDegree + G.dominationNumber ≤ Fintype.card V := by
  cases isEmpty_or_nonempty V
  · simp [maxDegree_of_subsingleton, dominationNumber_of_isEmpty]
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]
    exact G.degree_add_dominationNumber_le_card v

end DegreeBounds

/-! ### 2. Star, Claw, and Path Domination Numbers -/

section StarClawPath

/-- Every finite star graph has domination number `1`. -/
theorem dominationNumber_starGraph {V : Type*} [Fintype V] (c : V) :
    (starGraph c).dominationNumber = 1 := by
  have : Nonempty V := ⟨c⟩
  refine le_antisymm ?_ (starGraph c).one_le_dominationNumber_of_nonempty
  refine ((starGraph c).dominationNumber_le_of_isDominatingSet (S := {c})
    (isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_)).trans_eq
    (Finset.card_singleton c)
  have huc : u ≠ c := by simpa using hu
  exact ⟨c, Finset.mem_singleton_self c, starGraph_adj.mpr ⟨huc, Or.inr rfl⟩⟩

/-- Every `n`-leaf claw graph has domination number `1`. -/
theorem dominationNumber_clawGraph (n : ℕ) : (clawGraph n).dominationNumber = 1 := by
  refine le_antisymm ?_ (clawGraph n).one_le_dominationNumber_of_nonempty
  refine ((clawGraph n).dominationNumber_le_of_isDominatingSet (S := {none})
    (isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_)).trans_eq
    (Finset.card_singleton none)
  have hune : u ≠ none := by simpa using hu
  exact ⟨none, Finset.mem_singleton_self none, clawGraph_adj.mpr ⟨hune, Or.inr rfl⟩⟩

private lemma card_closedNeighborFinset_pathGraph_le (n : ℕ) (v : Fin n) :
    ((pathGraph n).closedNeighborFinset v).card ≤ 3 := by
  have himg : ((pathGraph n).closedNeighborFinset v).image Fin.val ⊆
      Finset.Icc (v.1 - 1) (v.1 + 1) := by
    intro k hk
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
    rw [mem_closedNeighborFinset, pathGraph_adj] at hw
    rw [Finset.mem_Icc]
    rcases hw with rfl | h | h <;> omega
  calc
    ((pathGraph n).closedNeighborFinset v).card
        = (((pathGraph n).closedNeighborFinset v).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Icc (v.1 - 1) (v.1 + 1)).card := Finset.card_le_card himg
    _ ≤ 3 := by rw [Nat.card_Icc]; omega

/-- The domination number of the `n`-vertex path graph is `(n + 2) / 3` (including `0` at
`n = 0`). -/
theorem dominationNumber_pathGraph (n : ℕ) : (pathGraph n).dominationNumber = (n + 2) / 3 := by
  refine le_antisymm ?_ ?_
  · let f : Fin ((n + 2) / 3) → Fin n := fun k ↦
      ⟨min (3 * k.1 + 1) (n - 1), by have hk := k.2; omega⟩
    let D : Finset (Fin n) := Finset.univ.image f
    have hD_dom : (pathGraph n).IsDominatingSet (D : Set (Fin n)) := by
      refine isDominatingSet_iff.mpr fun j ↦ or_iff_not_imp_left.mpr fun hj ↦ ?_
      have hk_lt : j.1 / 3 < (n + 2) / 3 := by have hjlt := j.2; omega
      let k : Fin ((n + 2) / 3) := ⟨j.1 / 3, hk_lt⟩
      have hfk_mem : f k ∈ D := Finset.mem_image_of_mem f (Finset.mem_univ k)
      have hne : f k ≠ j := fun heq ↦ hj (heq ▸ hfk_mem)
      refine ⟨f k, hfk_mem, pathGraph_adj.mpr ?_⟩
      have hval_ne : (f k).1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
      dsimp only [f, k] at hval_ne ⊢
      have hjlt := j.2
      omega
    have hD_card : D.card ≤ (n + 2) / 3 :=
      (Finset.card_image_le (s := Finset.univ)).trans_eq (by simp)
    exact ((pathGraph n).dominationNumber_le_of_isDominatingSet hD_dom).trans hD_card
  · obtain ⟨D, hD_dom, hD_card⟩ := (pathGraph n).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hD_card]
    have huniv : Finset.univ = D.biUnion (pathGraph n).closedNeighborFinset := by
      rw [← (pathGraph n).finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset D]
      exact ((pathGraph n).isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ D).mp
        hD_dom |>.symm
    have hn_le : n ≤ 3 * D.card := by
      calc
        n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
        _ = (D.biUnion (pathGraph n).closedNeighborFinset).card := by rw [huniv]
        _ ≤ ∑ v ∈ D, ((pathGraph n).closedNeighborFinset v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ D, 3 := Finset.sum_le_sum fun v _ ↦ card_closedNeighborFinset_pathGraph_le n v
        _ = 3 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega

/-- Every path graph on `n ≥ 2` vertices has exactly `2` leaves (its endpoints `0` and `n - 1`). -/
theorem card_leaves_pathGraph {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).leaves.card = 2 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
  have ha_deg : (pathGraph n).degree a = 1 :=
    degree_eq_one_iff_existsUnique_adj.mpr ⟨⟨1, by omega⟩, pathGraph_adj.mpr (by dsimp [a]; omega),
      fun w hw ↦ by dsimp only at hw; rw [pathGraph_adj] at hw; ext; dsimp [a] at hw ⊢; omega⟩
  have hb_deg : (pathGraph n).degree b = 1 :=
    degree_eq_one_iff_existsUnique_adj.mpr ⟨⟨n - 2, by omega⟩,
      pathGraph_adj.mpr (by dsimp [b]; omega),
      fun w hw ↦ by dsimp only at hw; rw [pathGraph_adj] at hw; ext; dsimp [b] at hw ⊢; omega⟩
  have hleaves : (pathGraph n).leaves = {a, b} := by
    ext v; rw [mem_leaves_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hv ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ ha_deg) (fun heq ↦ heq ▸ hb_deg)⟩
    by_contra hnot; push Not at hnot
    have hv0 : 0 < v.1 := Nat.pos_of_ne_zero fun h0 ↦ hnot.1 (Fin.ext h0)
    have hvn : v.1 + 1 < n := by
      have hvlt := v.2; have hvb : v.1 ≠ n - 1 := fun hb' ↦ hnot.2 (Fin.ext hb'); omega
    let v₁ : Fin n := ⟨v.1 - 1, by omega⟩
    let v₂ : Fin n := ⟨v.1 + 1, hvn⟩
    have h12 : v₁ ≠ v₂ := by simp [v₁, v₂, Fin.ext_iff]
    have hcard2 : 2 ≤ (pathGraph n).degree v := by
      rw [← (pathGraph n).card_neighborFinset_eq_degree]
      refine (Finset.card_pair h12).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
      rw [mem_neighborFinset, pathGraph_adj]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · dsimp [v₁]; omega
      · rw [Finset.mem_singleton.mp hz]; dsimp [v₂]; omega
    omega
  rw [hleaves, Finset.card_pair hab]

private lemma card_subtype_ne_add_one {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V // x ≠ v} + 1 = Fintype.card V := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

end StarClawPath

/-! ### 3. Leaf Deletion on Finite Graphs and Trees -/

section LeafDeletion

variable {V : Type*}

/-- Deleting a degree-`1` vertex `l` from a tree `G` yields a tree `G.deleteVertex l`. -/
theorem IsTree.isTree_deleteVertex_of_degree_eq_one {G : SimpleGraph V} (hT : G.IsTree) {l : V}
    [Fintype (G.neighborSet l)] (hl : G.degree l = 1) :
    (G.deleteVertex l).IsTree := by
  let iso : G.deleteVertex l ≃g G.induce ({l}ᶜ : Set V) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro x y
        simp only [Equiv.coe_fn_mk, induce_adj, deleteVertex_adj] }
  rw [iso.isTree_iff]
  exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩

/-- Deleting a neighbor `l` of `u` decreases the degree of `u` by `1`. -/
theorem degree_deleteVertex_of_adj (G : SimpleGraph V) {l u : V} (hadj : G.Adj l u)
    [Fintype (G.neighborSet u)] [Fintype ((G.deleteVertex l).neighborSet ⟨u, hadj.ne'⟩)] :
    (G.deleteVertex l).degree ⟨u, hadj.ne'⟩ = G.degree u - 1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let f : {v : V // v ≠ l} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have himg : ((G.deleteVertex l).neighborFinset ⟨u, hadj.ne'⟩).map f =
      (G.neighborFinset u).erase l := by
    ext w
    simp only [Finset.mem_map, mem_neighborFinset, deleteVertex_adj, Finset.mem_erase, f,
      Function.Embedding.coeFn_mk]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, hx⟩, hux, rfl⟩
      exact ⟨hx, hux⟩
    · rintro ⟨hwl, huw⟩
      exact ⟨⟨w, hwl⟩, huw, rfl⟩
  have hl_mem : l ∈ G.neighborFinset u := (G.mem_neighborFinset u l).mpr hadj.symm
  rw [← Finset.card_map f, himg, Finset.card_erase_of_mem hl_mem]

/-- Deleting a vertex `l` not adjacent to `w` leaves the degree of `w` unchanged. -/
theorem degree_deleteVertex_of_not_adj (G : SimpleGraph V) {l w : V} (hw : w ≠ l)
    (hn : ¬G.Adj l w) [Fintype (G.neighborSet w)]
    [Fintype ((G.deleteVertex l).neighborSet ⟨w, hw⟩)] :
    (G.deleteVertex l).degree ⟨w, hw⟩ = G.degree w := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let f : {v : V // v ≠ l} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have himg : ((G.deleteVertex l).neighborFinset ⟨w, hw⟩).map f = G.neighborFinset w := by
    ext z
    simp only [Finset.mem_map, mem_neighborFinset, deleteVertex_adj, f,
      Function.Embedding.coeFn_mk]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, _⟩, hwx, rfl⟩
      exact hwx
    · intro hwz
      have hzl : z ≠ l := fun h ↦ hn (h ▸ hwz.symm)
      exact ⟨⟨z, hzl⟩, hwz, rfl⟩
  rw [← Finset.card_map f, himg]

/-- Deleting a degree-`1` vertex `l` adjacent to `u` drops the degree of `u` by `1` and leaves the
degrees of all other vertices `w ≠ u` unchanged. -/
theorem degree_deleteVertex_of_degree_eq_one (G : SimpleGraph V) {l u : V}
    [Fintype (G.neighborSet l)] (hl : G.degree l = 1) (hadj : G.Adj l u)
    [Fintype (G.neighborSet u)] [Fintype ((G.deleteVertex l).neighborSet ⟨u, hadj.ne'⟩)] :
    (G.deleteVertex l).degree ⟨u, hadj.ne'⟩ = G.degree u - 1 ∧
      ∀ (w : V) (hw : w ≠ l) [Fintype (G.neighborSet w)]
        [Fintype ((G.deleteVertex l).neighborSet ⟨w, hw⟩)],
        w ≠ u → (G.deleteVertex l).degree ⟨w, hw⟩ = G.degree w := by
  refine ⟨G.degree_deleteVertex_of_adj hadj, fun w hw _ _ hwu ↦ ?_⟩
  refine G.degree_deleteVertex_of_not_adj hw (fun hlw ↦ hwu ?_)
  obtain ⟨u', _, huniq⟩ := (G.degree_eq_one_iff_existsUnique_adj (v := l)).mp hl
  exact (huniq w hlw).trans (huniq u hadj).symm

/-- Leaf-count update upon deleting a leaf `l` whose unique neighbor `u` has degree `≥ 2`. -/
theorem card_leaves_deleteVertex_of_degree_eq_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {l u : V} (hl : G.degree l = 1) (hadj : G.Adj l u)
    (hu : 2 ≤ G.degree u) :
    (G.deleteVertex l).leaves.card =
      if G.degree u = 2 then G.leaves.card else G.leaves.card - 1 := by
  let f : {v : V // v ≠ l} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hdeg_u := G.degree_deleteVertex_of_adj hadj
  have hdeg_ne : ∀ (w : {v : V // v ≠ l}), w.1 ≠ u → (G.deleteVertex l).degree w = G.degree w.1 :=
    fun w hwu ↦ (G.degree_deleteVertex_of_degree_eq_one hl hadj).2 w.1 w.2 hwu
  have hl_leaf : l ∈ G.leaves := mem_leaves_iff.mpr hl
  have hu_not_leaf : u ∉ G.leaves := by rw [mem_leaves_iff]; omega
  by_cases hu2 : G.degree u = 2
  · simp only [hu2, ↓reduceIte]
    have himg : ((G.deleteVertex l).leaves).map f = insert u (G.leaves.erase l) := by
      ext w
      simp only [Finset.mem_map, mem_leaves_iff, Finset.mem_insert, Finset.mem_erase, f,
        Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ ?_, ?_⟩
      · by_cases hxu : x.1 = u
        · exact Or.inl hxu
        · exact Or.inr ⟨x.2, (hdeg_ne x hxu) ▸ hx⟩
      · rintro (hwu | ⟨hwl, hdegw⟩)
        · exact ⟨⟨u, hadj.ne'⟩, by rw [hdeg_u, hu2], hwu.symm⟩
        · exact ⟨⟨w, hwl⟩, by rw [hdeg_ne ⟨w, hwl⟩ fun h ↦ hu_not_leaf
            (mem_leaves_iff.mpr (h ▸ hdegw)), hdegw], rfl⟩
    have hu_not_erase : u ∉ G.leaves.erase l := fun h ↦ hu_not_leaf (Finset.erase_subset l _ h)
    rw [← Finset.card_map f, himg, Finset.card_insert_of_notMem hu_not_erase,
      Finset.card_erase_of_mem hl_leaf]
    have hpos : 1 ≤ G.leaves.card := Finset.card_pos.mpr ⟨l, hl_leaf⟩
    omega
  · simp only [hu2, ↓reduceIte]
    have hu'_not_leaf : ⟨u, hadj.ne'⟩ ∉ (G.deleteVertex l).leaves := by
      rw [mem_leaves_iff, hdeg_u]; omega
    have himg : ((G.deleteVertex l).leaves).map f = G.leaves.erase l := by
      ext w
      simp only [Finset.mem_map, mem_leaves_iff, Finset.mem_erase, f,
        Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ ?_, fun ⟨hwl, hdegw⟩ ↦ ⟨⟨w, hwl⟩, by
        rw [hdeg_ne ⟨w, hwl⟩ fun h ↦ hu_not_leaf (mem_leaves_iff.mpr (h ▸ hdegw)), hdegw], rfl⟩⟩
      have hxu : x.1 ≠ u := fun h ↦ hu'_not_leaf ((Subtype.ext h : x = ⟨u, hadj.ne'⟩) ▸
        mem_leaves_iff.mpr hx)
      exact ⟨x.2, (hdeg_ne x hxu) ▸ hx⟩
    rw [← Finset.card_map f, himg, Finset.card_erase_of_mem hl_leaf]

private lemma dominationNumber_le_add_one_of_emb {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (u : V) (f : W ↪ V)
    (h_adj : ∀ x y : W, H.Adj x y → G.Adj (f x) (f y))
    (h_cover : ∀ x : V, x ≠ u → (∃ y : W, f y = x) ∨ G.Adj x u) :
    G.dominationNumber ≤ H.dominationNumber + 1 := by
  classical
  obtain ⟨D', hD'_dom, hD'_card⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
  let D : Finset V := insert u (D'.map f)
  have hD_dom : G.IsDominatingSet (D : Set V) := by
    refine isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ ?_
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_map, not_or] at hx
    rcases h_cover x hx.1 with ⟨y, rfl⟩ | hadj
    · have hy : y ∉ D' := fun h ↦ hx.2 ⟨y, h, rfl⟩
      obtain ⟨z, hzD', hyz⟩ := (isDominatingSet_iff.mp hD'_dom y).resolve_left hy
      exact ⟨f z,
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨z, hzD', rfl⟩)),
        h_adj y z hyz⟩
    · exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u _), hadj⟩
  have hD_card : D.card ≤ D'.card + 1 :=
    (Finset.card_insert_le _ _).trans (by rw [Finset.card_map])
  exact (G.dominationNumber_le_of_isDominatingSet hD_dom).trans (hD'_card ▸ hD_card)

/-- Deleting a degree-`1` vertex `l` never increases the domination number of a finite graph `G`. -/
theorem dominationNumber_deleteVertex_le [Fintype V] (G : SimpleGraph V) {l : V}
    [Fintype (G.neighborSet l)] [Fintype {v : V // v ≠ l}] (hl : G.degree l = 1) :
    (G.deleteVertex l).dominationNumber ≤ G.dominationNumber := by
  classical
  obtain ⟨u, hadj, huniq⟩ := (G.degree_eq_one_iff_existsUnique_adj (v := l)).mp hl
  obtain ⟨D, hD_dom, hD_card⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hD_card]
  let f : {v : V // v ≠ l} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let D₀ : Finset {v : V // v ≠ l} := D.preimage f f.injective.injOn
  have hD₀_card : D₀.card ≤ D.card := by
    have hmap : D₀.map f ⊆ D := fun v hv ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_preimage.mp hx
    simpa [Finset.card_map] using Finset.card_le_card hmap
  by_cases hlD : l ∈ D
  · by_cases huD : u ∈ D
    · have hD₀_dom : (G.deleteVertex l).IsDominatingSet (D₀ : Set {v : V // v ≠ l}) := by
        refine isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ ?_
        have hxD : x.1 ∉ D := fun h ↦ hx (Finset.mem_coe.mpr (Finset.mem_preimage.mpr h))
        obtain ⟨v, hvD, hxv⟩ := (isDominatingSet_iff.mp hD_dom x.1).resolve_left hxD
        have hvl : v ≠ l := fun h ↦ hxD ((huniq x.1 (h ▸ hxv).symm) ▸ huD)
        exact ⟨⟨v, hvl⟩, Finset.mem_coe.mpr (Finset.mem_preimage.mpr hvD), hxv⟩
      exact ((G.deleteVertex l).dominationNumber_le_of_isDominatingSet hD₀_dom).trans hD₀_card
    · let D' : Finset {v : V // v ≠ l} := insert ⟨u, hadj.ne'⟩ D₀
      have hD'_dom : (G.deleteVertex l).IsDominatingSet (D' : Set {v : V // v ≠ l}) := by
        refine isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ ?_
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_preimage, not_or] at hx
        have hxu : x.1 ≠ u := fun h ↦ hx.1 (Subtype.ext h)
        obtain ⟨v, hvD, hxv⟩ := (isDominatingSet_iff.mp hD_dom x.1).resolve_left hx.2
        have hvl : v ≠ l := fun h ↦ hxu (huniq x.1 (h ▸ hxv).symm)
        exact ⟨⟨v, hvl⟩,
          Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_preimage.mpr hvD)), hxv⟩
      have hD'_card : D'.card ≤ D.card := by
        have hpre_sub : D₀.map f = D.erase l := by
          ext v
          simp only [D₀, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase, f,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ ⟨x.2, hx⟩, fun ⟨hvl, hvD⟩ ↦ ⟨⟨v, hvl⟩, hvD, rfl⟩⟩
        have hpre_card : D₀.card = D.card - 1 := by
          rw [← Finset.card_map f, hpre_sub, Finset.card_erase_of_mem hlD]
        have hu_not_pre : ⟨u, hadj.ne'⟩ ∉ D₀ := fun h ↦ huD (Finset.mem_preimage.mp h)
        have h1 : 1 ≤ D.card := Finset.card_pos.mpr ⟨l, hlD⟩
        rw [Finset.card_insert_of_notMem hu_not_pre, hpre_card]
        omega
      exact ((G.deleteVertex l).dominationNumber_le_of_isDominatingSet hD'_dom).trans hD'_card
  · have hD₀_dom : (G.deleteVertex l).IsDominatingSet (D₀ : Set {v : V // v ≠ l}) := by
      refine isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ ?_
      have hxD : x.1 ∉ D := fun h ↦ hx (Finset.mem_coe.mpr (Finset.mem_preimage.mpr h))
      obtain ⟨v, hvD, hxv⟩ := (isDominatingSet_iff.mp hD_dom x.1).resolve_left hxD
      have hvl : v ≠ l := fun h ↦ hlD (h ▸ hvD)
      exact ⟨⟨v, hvl⟩, Finset.mem_coe.mpr (Finset.mem_preimage.mpr hvD), hxv⟩
    exact ((G.deleteVertex l).dominationNumber_le_of_isDominatingSet hD₀_dom).trans hD₀_card

/-- Deleting any vertex `v` decreases the domination number of `G` by at most `1`. -/
theorem le_dominationNumber_deleteVertex_add_one [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype {w : V // w ≠ v}] :
    G.dominationNumber ≤ (G.deleteVertex v).dominationNumber + 1 :=
  dominationNumber_le_add_one_of_emb v ⟨Subtype.val, Subtype.val_injective⟩
    (fun _ _ h ↦ h) (fun x hx ↦ Or.inl ⟨⟨x, hx⟩, rfl⟩)

/-- If `l ≠ l'` are two degree-`1` neighbors of the same vertex `u`, then deleting `l` preserves
the domination number of `G`. -/
theorem dominationNumber_eq_dominationNumber_deleteVertex_of_two_leaf_neighbors [Fintype V]
    (G : SimpleGraph V) {l l' u : V} (hne : l ≠ l') [Fintype (G.neighborSet l)]
    [Fintype (G.neighborSet l')] [Fintype {v : V // v ≠ l}] (hl : G.degree l = 1)
    (hl' : G.degree l' = 1) (hadj : G.Adj l u) (hadj' : G.Adj l' u) :
    (G.deleteVertex l).dominationNumber = G.dominationNumber := by
  classical
  refine le_antisymm (G.dominationNumber_deleteVertex_le hl) ?_
  obtain ⟨_, _, huniq'⟩ := (G.degree_eq_one_iff_existsUnique_adj (v := l')).mp hl'
  obtain ⟨D', hD'_dom, hD'_card⟩ :=
    (G.deleteVertex l).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hD'_card]
  let f : {v : V // v ≠ l} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hl'_ne : l' ≠ l := hne.symm
  have hu_ne : u ≠ l := hadj.ne'
  by_cases huD' : ⟨u, hu_ne⟩ ∈ D'
  · have hD_dom : G.IsDominatingSet ((D'.map f : Finset V) : Set V) :=
        isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ by
      have hxD : x ∉ D'.map f := Finset.mem_coe.not.mp hx
      by_cases hxl : x = l
      · subst hxl
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨u, hu_ne⟩, huD', rfl⟩), hadj⟩
      · obtain ⟨y, hyD', hxy⟩ := (isDominatingSet_iff.mp hD'_dom ⟨x, hxl⟩).resolve_left
          fun h ↦ hxD (Finset.mem_map.mpr ⟨_, h, rfl⟩)
        exact ⟨y.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨y, hyD', rfl⟩), hxy⟩
    exact (G.dominationNumber_le_of_isDominatingSet hD_dom).trans_eq (Finset.card_map f)
  · have hl'_mem : ⟨l', hl'_ne⟩ ∈ D' := by
      by_contra hl'_not
      obtain ⟨y, hyD', hly⟩ := (isDominatingSet_iff.mp hD'_dom ⟨l', hl'_ne⟩).resolve_left hl'_not
      exact huD' (((Subtype.ext ((huniq' y.1 hly).trans (huniq' u hadj').symm) :
        y = ⟨u, hu_ne⟩)) ▸ hyD')
    let D : Finset V := insert u ((D'.erase ⟨l', hl'_ne⟩).map f)
    have hD_dom : G.IsDominatingSet (D : Set V) :=
        isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ by
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_map, not_or] at hx
      by_cases hxl : x = l
      · subst hxl; exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u _), hadj⟩
      · by_cases hxl' : x = l'
        · subst hxl'; exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u _), hadj'⟩
        · have hx' : (⟨x, hxl⟩ : {v : V // v ≠ l}) ∉ D' := fun hm ↦
            hx.2 ⟨⟨x, hxl⟩, Finset.mem_erase.mpr ⟨fun heq ↦ hxl' (congrArg Subtype.val heq), hm⟩,
              rfl⟩
          obtain ⟨y, hyD', hxy⟩ := (isDominatingSet_iff.mp hD'_dom ⟨x, hxl⟩).resolve_left hx'
          have hyl' : y ≠ ⟨l', hl'_ne⟩ := fun hy_eq ↦
            hx.1 ((huniq' x (hy_eq ▸ hxy).symm).trans (huniq' u hadj').symm)
          exact ⟨y.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨y, Finset.mem_erase.mpr ⟨hyl', hyD'⟩, rfl⟩)), hxy⟩
    have hu_not_map : u ∉ (D'.erase ⟨l', hl'_ne⟩).map f := fun hmem ↦ by
      obtain ⟨y, hy, hyu⟩ := Finset.mem_map.mp hmem
      exact huD' ((Subtype.ext hyu : y = ⟨u, hu_ne⟩) ▸ Finset.erase_subset _ _ hy)
    have hD_card : D.card = D'.card := by
      rw [Finset.card_insert_of_notMem hu_not_map, Finset.card_map,
        Finset.card_erase_of_mem hl'_mem]
      have hpos : 1 ≤ D'.card := Finset.card_pos.mpr ⟨⟨l', hl'_ne⟩, hl'_mem⟩
      omega
    exact (G.dominationNumber_le_of_isDominatingSet hD_dom).trans_eq hD_card

end LeafDeletion

/-! ### 4. Ore's Bound for Trees -/

section OreBound

/-- **Ore's bound for trees**: every finite tree on `n ≥ 2` vertices satisfies `2 * γ(G) ≤ n`. -/
theorem IsTree.two_mul_dominationNumber_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    2 * G.dominationNumber ≤ Fintype.card V := by
  classical
  let c : G.Coloring (Fin 2) := hT.coloringTwo
  let S : Fin 2 → Finset V := fun k ↦ Finset.univ.filter fun v ↦ c v = k
  have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  have hpart : S 0 ∪ S 1 = Finset.univ := by
    ext v; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hfin2 (c v)
  have hdisj : Disjoint (S 0) (S 1) := Finset.disjoint_filter.mpr fun v _ h0 h1 ↦ by omega
  have hsum : (S 0).card + (S 1).card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ]
  have h_all_adj : ∀ u : V, ∃ v : V, G.Adj u v := fun u ↦ by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v, hv⟩ := exists_ne u
    exact ⟨(hT.uniquePath u v).snd, (hT.uniquePath u v).adj_snd (Walk.not_nil_of_ne hv.symm)⟩
  have hS_dom : ∀ k : Fin 2, G.IsDominatingSet (S k : Set V) := fun k ↦
      isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hu
    obtain ⟨v, hadj⟩ := h_all_adj u
    refine ⟨v, ?_, hadj⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S]
    have hval := c.valid hadj
    fin_cases k <;> rcases hfin2 (c u) with hcu | hcu <;> rcases hfin2 (c v) with hcv | hcv
    all_goals first | exact absurd (hcu.trans hcv.symm) hval | exact absurd hcu hu | exact hcv
  have h0 := G.dominationNumber_le_of_isDominatingSet (hS_dom 0)
  have h1 := G.dominationNumber_le_of_isDominatingSet (hS_dom 1)
  omega

end OreBound

/-! ### 5. Degree-Excess Identity, Longest-Path End Structure, and Leaf-Domination Bound -/

section LeafDominationBound

variable {V : Type*} {G : SimpleGraph V}

/-- **Degree-excess identity on finite trees**: for any finite tree on at least `2` vertices,
`∑_{deg(v) ≥ 3} (deg(v) - 2) = |leaves(G)| - 2`. -/
theorem IsTree.sum_degree_sub_two_eq_card_leaves_sub_two [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ 3 ≤ G.degree v), (G.degree v - 2) = G.leaves.card - 2 := by
  classical
  have hdeg_sum : (∑ v : V, (G.degree v : ℤ)) = 2 * (Fintype.card V : ℤ) - 2 := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 := hT.card_edgeFinset
    have h1z : (∑ v : V, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
      rw [← Nat.cast_sum, h1, Nat.cast_mul]; norm_num
    omega
  have h_tot : ∑ v : V, ((G.degree v : ℤ) - 2) = -2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdeg_sum]; ring
  let B := Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v)
  let D₂ := Finset.univ.filter (fun v : V ↦ G.degree v = 2)
  have hdisjLB : Disjoint G.leaves B := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    rw [mem_leaves_iff] at h1; rw [Finset.mem_filter] at h2; omega
  have hdisjLD : Disjoint (G.leaves ∪ B) D₂ := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    rw [Finset.mem_filter] at h2
    rcases Finset.mem_union.mp h1 with hL | hB
    · rw [mem_leaves_iff] at hL; omega
    · rw [Finset.mem_filter] at hB; omega
  have huniv : G.leaves ∪ B ∪ D₂ = Finset.univ := by
    ext v; simp only [Finset.mem_union, mem_leaves_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true, B, D₂]
    have := hT.one_le_degree hcard v; omega
  have h_split : ∑ v : V, ((G.degree v : ℤ) - 2) =
      -(G.leaves.card : ℤ) + ∑ v ∈ B, ((G.degree v - 2 : ℕ) : ℤ) := by
    have hL : ∑ v ∈ G.leaves, ((G.degree v : ℤ) - 2) = -(G.leaves.card : ℤ) := by
      rw [Finset.sum_congr rfl fun v hv ↦ by rw [mem_leaves_iff.mp hv],
        Finset.sum_const, nsmul_eq_mul]; ring
    have hD : ∑ v ∈ D₂, ((G.degree v : ℤ) - 2) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]; norm_num
    have hB : ∑ v ∈ B, ((G.degree v : ℤ) - 2) = ∑ v ∈ B, ((G.degree v - 2 : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun v hv ↦ by have := (Finset.mem_filter.mp hv).2; omega
    calc ∑ v : V, ((G.degree v : ℤ) - 2)
        = ∑ v ∈ G.leaves ∪ B ∪ D₂, ((G.degree v : ℤ) - 2) := by rw [huniv]
      _ = -(G.leaves.card : ℤ) + ∑ v ∈ B, ((G.degree v - 2 : ℕ) : ℤ) := by
          rw [Finset.sum_union hdisjLD, Finset.sum_union hdisjLB, hL, hD, hB, add_zero]
  have h2le : 2 ≤ G.leaves.card := hT.two_le_card_leaves hcard
  have hcast : ((∑ v ∈ B, (G.degree v - 2) : ℕ) : ℤ) = ((G.leaves.card - 2 : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Int.ofNat_sub h2le]; omega
  exact Int.natCast_inj.mp hcast

private lemma IsTree.degree_start_eq_one_of_longestPath [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hp_ne : ¬p.Nil)
    (hmax : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    G.degree u = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨p.snd, p.adj_snd hp_ne, fun w hw ↦ ?_⟩
  have hw_mem : w ∈ p.support := by
    by_contra hnot
    have hle := hmax w v _ ((Walk.cons_isPath_iff hw.symm p).mpr ⟨hp, hnot⟩)
    rw [Walk.length_cons] at hle
    omega
  exact hT.isAcyclic.eq_snd_of_adj_start hp hw hw_mem

private lemma IsTree.eq_snd_of_degree_snd_eq_one [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) {u x : V} (hux : u ≠ x)
    (hdeg : G.degree (hT.uniquePath u x).snd = 1) :
    x = (hT.uniquePath u x).snd := by
  let p := hT.uniquePath u x
  have hp_ne : ¬p.Nil := Walk.not_nil_of_ne hux
  by_contra hne
  have ht_ne : ¬p.tail.Nil := by
    rw [Walk.not_nil_iff_lt_length]
    have hlen := p.length_tail_add_one hp_ne
    by_contra h0
    have h1 : p.length = 1 := by omega
    exact hne (by simpa [h1] using p.getVert_length.symm)
  let tsnd : V := p.tail.snd
  have hadj_tsnd : G.Adj p.snd tsnd := p.tail.adj_snd ht_ne
  obtain ⟨_, -, huniq⟩ := (G.degree_eq_one_iff_existsUnique_adj (v := p.snd)).mp hdeg
  have htsnd_u : tsnd = u := (huniq tsnd hadj_tsnd).trans (huniq u (p.adj_snd hp_ne).symm).symm
  have hp_cons : (Walk.cons (p.adj_snd hp_ne) p.tail).IsPath := by
    rw [Walk.cons_tail_eq p hp_ne]
    exact hT.uniquePath_isPath u x
  have hu_not : u ∉ p.tail.support := ((Walk.cons_isPath_iff _ _).mp hp_cons).2
  exact hu_not ((congrArg (· ∈ p.tail.support) htsnd_u).mp (p.tail.getVert_mem_support 1))

private lemma IsTree.two_le_degree_of_leaf_adj [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) {l u : V} (hl : G.degree l = 1) (hadj : G.Adj l u)
    (hcard : 3 ≤ Fintype.card V) :
    2 ≤ G.degree u := by
  classical
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({l, u} : Finset V))
    (t := Finset.univ) (by rw [Finset.card_pair hadj.ne, Finset.card_univ]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  let p := hT.uniquePath u w
  have hp_ne : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hw.2)
  have hsnd_ne_l : p.snd ≠ l := fun heq ↦ hw.1 <| by
    have heq_w := hT.eq_snd_of_degree_snd_eq_one (Ne.symm hw.2) (heq ▸ hl)
    exact heq_w.trans heq
  rw [← G.card_neighborFinset_eq_degree]
  refine (Finset.card_pair hsnd_ne_l.symm).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
  rw [mem_neighborFinset]
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hadj.symm
  · rw [Finset.mem_singleton.mp hz]; exact p.adj_snd hp_ne

/-- If a finite tree `G` has `2 ≤ G.dominationNumber`, then every longest path in `G` has length
at least `3` (in particular, `G` contains a longest path of length `≥ 3`). -/
theorem IsTree.exists_longestPath_ge_three_of_two_le_dominationNumber [Fintype V]
    (hT : G.IsTree) (hdom : 2 ≤ G.dominationNumber) :
    ∃ (a b : V) (p : G.Walk a b),
      p.IsPath ∧ 3 ≤ p.length ∧ ∀ (u v : V) (q : G.Walk u v), q.IsPath → q.length ≤ p.length := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨a, b, p, hp, ?_, hmax⟩
  by_contra hlt
  by_cases hle1 : p.length ≤ 1
  · have ha_dom : G.IsDominatingSet (({a} : Finset V) : Set V) :=
        isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ by
      have hxa : x ≠ a := by simpa using hx
      let q := hT.uniquePath a x
      have hq_len := hmax a x q (hT.uniquePath_isPath a x)
      have hq_pos := (Walk.not_nil_iff_lt_length (p := q)).mp (Walk.not_nil_of_ne hxa.symm)
      have hq1 : q.length = 1 := by omega
      exact ⟨a, Finset.mem_singleton_self a, (q.adj_of_length_eq_one hq1).symm⟩
    have hle : G.dominationNumber ≤ 1 :=
      (G.dominationNumber_le_of_isDominatingSet ha_dom).trans_eq (Finset.card_singleton a)
    omega
  · have hp2 : p.length = 2 := by omega
    have hp_ne : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    let c := p.snd
    have hac : G.Adj a c := p.adj_snd hp_ne
    have htail_len : p.tail.length = 1 := by
      have := p.length_tail_add_one hp_ne; omega
    have hcb : G.Adj c b := p.tail.adj_of_length_eq_one htail_len
    have hab : a ≠ b := fun heq ↦ by
      have h02 : p.getVert 0 = p.getVert 2 := by
        rw [Walk.getVert_zero, ← hp2, Walk.getVert_length, heq]
      have := hp.getVert_injOn (x₁ := 0) (x₂ := 2) (by simp) (by simp [hp2]) h02
      omega
    have hc_dom : G.IsDominatingSet (({c} : Finset V) : Set V) :=
        isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ by
      have hxc : x ≠ c := by simpa using hx
      let q := hT.uniquePath c x
      have hq_path := hT.uniquePath_isPath c x
      have hq_len := hmax c x q hq_path
      have hq_pos := (Walk.not_nil_iff_lt_length (p := q)).mp (Walk.not_nil_of_ne hxc.symm)
      by_cases hq1 : q.length = 1
      · exact ⟨c, Finset.mem_singleton_self c, (q.adj_of_length_eq_one hq1).symm⟩
      · exfalso
        have ha_mem : a ∈ q.support := by
          by_contra hnot
          have hle := hmax a x _ ((Walk.cons_isPath_iff hac q).mpr ⟨hq_path, hnot⟩)
          rw [Walk.length_cons] at hle; omega
        have hb_mem : b ∈ q.support := by
          by_contra hnot
          have hle := hmax b x _ ((Walk.cons_isPath_iff hcb.symm q).mpr ⟨hq_path, hnot⟩)
          rw [Walk.length_cons] at hle; omega
        exact hab ((hT.isAcyclic.eq_snd_of_adj_start hq_path hac.symm ha_mem).trans
          (hT.isAcyclic.eq_snd_of_adj_start hq_path hcb hb_mem).symm)
    have hle1 : G.dominationNumber ≤ 1 :=
      (G.dominationNumber_le_of_isDominatingSet hc_dom).trans_eq (Finset.card_singleton c)
    omega

private lemma isPath_start_ne_tail_snd {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hp_ne : ¬p.Nil) (ht_ne : ¬p.tail.Nil) : u ≠ p.tail.snd := by
  intro heq
  have hcons : p = Walk.cons (p.adj_snd hp_ne) p.tail := (Walk.cons_tail_eq p hp_ne).symm
  have hlen2 : 2 ≤ p.length := by
    have := p.length_tail_add_one hp_ne
    have := Walk.not_nil_iff_lt_length.mp ht_ne
    omega
  have h02 : p.getVert 0 = p.getVert 2 := by
    rw [Walk.getVert_zero]
    calc
      u = p.tail.snd := heq
      _ = (Walk.cons (p.adj_snd hp_ne) p.tail).getVert 2 := rfl
      _ = p.getVert 2 := by rw [← hcons]
  have := hp.getVert_injOn (by simp) (by simp [hlen2]) h02
  omega

/-- **Longest-path end structure**: if a finite tree `G` has `2 ≤ G.dominationNumber`, then it
contains a vertex `v₂` adjacent to `v₃` (of degree `≥ 2`) and to at least one leaf `v₁ ≠ v₃` such
that every neighbor of `v₂` other than `v₃` is a leaf of degree `1`. -/
theorem IsTree.exists_end_of_longestPath [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) (hdom : 2 ≤ G.dominationNumber) :
    ∃ v₁ v₂ v₃ : V, G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ v₁ ≠ v₃ ∧ G.degree v₁ = 1 ∧
      2 ≤ G.degree v₃ ∧ ∀ w : V, G.Adj v₂ w → w ≠ v₃ → G.degree w = 1 := by
  classical
  obtain ⟨v₁, b, p, hp, hlen3, hmax⟩ :=
    hT.exists_longestPath_ge_three_of_two_le_dominationNumber hdom
  have hp_ne : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  let v₂ := p.snd
  let p₂ := p.tail
  have hp₂ : p₂.IsPath := hp.tail
  have hp₂_len : p₂.length + 1 = p.length := p.length_tail_add_one hp_ne
  have hp₂_ne : ¬p₂.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  let v₃ := p₂.snd
  have hv₁₃ : v₁ ≠ v₃ := isPath_start_ne_tail_snd hp hp_ne hp₂_ne
  have hdeg₁ : G.degree v₁ = 1 := hT.degree_start_eq_one_of_longestPath hp hp_ne hmax
  have hdeg₃ : 2 ≤ G.degree v₃ := by
    let p₃ := p₂.tail
    have hp₃_len : p₃.length + 1 = p₂.length := p₂.length_tail_add_one hp₂_ne
    have hp₃_ne : ¬p₃.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hv₂₄ : v₂ ≠ p₃.snd := isPath_start_ne_tail_snd hp₂ hp₂_ne hp₃_ne
    rw [← G.card_neighborFinset_eq_degree]
    refine (Finset.card_pair hv₂₄).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
    rw [mem_neighborFinset]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (p₂.adj_snd hp₂_ne).symm
    · rw [Finset.mem_singleton.mp hz]; exact p₃.adj_snd hp₃_ne
  refine ⟨v₁, v₂, v₃, p.adj_snd hp_ne, p₂.adj_snd hp₂_ne, hv₁₃, hdeg₁, hdeg₃, fun w hw hw₃ ↦ ?_⟩
  have hw_notMem : w ∉ p₂.support := fun hmem ↦ hw₃ (hT.isAcyclic.eq_snd_of_adj_start hp₂ hw hmem)
  let p' : G.Walk w b := Walk.cons hw.symm p₂
  have hp' : p'.IsPath := (Walk.cons_isPath_iff hw.symm p₂).mpr ⟨hp₂, hw_notMem⟩
  have hmax' : ∀ (a' b' : V) (q : G.Walk a' b'), q.IsPath → q.length ≤ p'.length :=
    fun _ _ q hq ↦ by
      have hq_le := hmax _ _ q hq
      have hp'_len : p'.length = p.length := by
        change (Walk.cons hw.symm p₂).length = p.length
        rw [Walk.length_cons, hp₂_len]
      omega
  exact hT.degree_start_eq_one_of_longestPath hp' Walk.not_nil_cons hmax'

/-- **Leaf-domination inequality on finite trees**: for every finite tree `G` on `n ≥ 2`
vertices, `3 * γ(G) ≤ n + |leaves(G)|`. -/
theorem IsTree.three_mul_dominationNumber_le_card_add_card_leaves [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    3 * G.dominationNumber ≤ Fintype.card V + G.leaves.card := by
  suffices hmain : ∀ n : ℕ, ∀ {W : Type _} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj],
      Fintype.card W = n → H.IsTree → 2 ≤ Fintype.card W →
      3 * H.dominationNumber ≤ Fintype.card W + H.leaves.card from
    hmain (Fintype.card V) rfl hT hcard
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro W _ H _ hn hHT hcardW
  classical
  by_cases hdom1 : H.dominationNumber ≤ 1
  · have := hHT.two_le_card_leaves hcardW; omega
  · obtain ⟨v₁, v₂, v₃, hv₁₂, hv₂₃, hv₁₃, hdeg₁, hdeg₃, hleaf₂⟩ :=
      hHT.exists_end_of_longestPath (by omega)
    let H₁ := H.deleteVertex v₁
    have hT₁ : H₁.IsTree := hHT.isTree_deleteVertex_of_degree_eq_one hdeg₁
    have hcard₁ := card_subtype_ne_add_one v₁
    by_cases hdeg₂_ge3 : 3 ≤ H.degree v₂
    · have hsub_lt : ({v₁, v₃} : Finset W).card < (H.neighborFinset v₂).card := by
        rw [H.card_neighborFinset_eq_degree]; exact Finset.card_le_two.trans_lt (by omega)
      obtain ⟨v₁', hv₁'_nbr, hv₁'_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub_lt
      rw [mem_neighborFinset] at hv₁'_nbr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₁'_not
      have hdeg₁' : H.degree v₁' = 1 := hleaf₂ v₁' hv₁'_nbr hv₁'_not.2
      have hW₁_ge2 : 2 ≤ Fintype.card {v : W // v ≠ v₁} :=
        @Fintype.one_lt_card _ _ ⟨⟨⟨v₂, hv₁₂.ne'⟩, ⟨v₃, hv₁₃.symm⟩,
          fun h ↦ hv₂₃.ne (congrArg Subtype.val h)⟩⟩
      have hdom_eq : H₁.dominationNumber = H.dominationNumber :=
        H.dominationNumber_eq_dominationNumber_deleteVertex_of_two_leaf_neighbors
          (Ne.symm hv₁'_not.1) hdeg₁ hdeg₁' hv₁₂ hv₁'_nbr.symm
      have hleaves₁ : H₁.leaves.card = H.leaves.card - 1 := by
        have hne2 : H.degree v₂ ≠ 2 := by omega
        simpa [hne2] using H.card_leaves_deleteVertex_of_degree_eq_one hdeg₁ hv₁₂ (by omega)
      have hih := ih (Fintype.card {v : W // v ≠ v₁}) (by omega) rfl hT₁ hW₁_ge2
      have hv₁_leaf : 1 ≤ H.leaves.card := Finset.card_pos.mpr ⟨v₁, mem_leaves_iff.mpr hdeg₁⟩
      omega
    · have hdeg₂_ge2 : 2 ≤ H.degree v₂ := by
        rw [← H.card_neighborFinset_eq_degree]
        refine (Finset.card_pair hv₁₃).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
        rcases Finset.mem_insert.mp hz with hv₁z | hz
        · rw [hv₁z]; exact (H.mem_neighborFinset v₂ v₁).mpr hv₁₂.symm
        · rw [Finset.mem_singleton.mp hz]; exact (H.mem_neighborFinset v₂ v₃).mpr hv₂₃
      have hdeg₂_eq2 : H.degree v₂ = 2 := by omega
      have hdeg₁_v₂ : H₁.degree ⟨v₂, hv₁₂.ne'⟩ = 1 := by
        rw [H.degree_deleteVertex_of_adj hv₁₂, hdeg₂_eq2]
      have hdeg₁_v₃ : H₁.degree ⟨v₃, hv₁₃.symm⟩ = H.degree v₃ :=
        (H.degree_deleteVertex_of_degree_eq_one hdeg₁ hv₁₂).2 v₃ hv₁₃.symm hv₂₃.ne'
      have hleaves₁ : H₁.leaves.card = H.leaves.card := by
        simpa [hdeg₂_eq2] using H.card_leaves_deleteVertex_of_degree_eq_one hdeg₁ hv₁₂ hdeg₂_ge2
      let v₂' : {v : W // v ≠ v₁} := ⟨v₂, hv₁₂.ne'⟩
      let v₃' : {v : W // v ≠ v₁} := ⟨v₃, hv₁₃.symm⟩
      let H₂ := H₁.deleteVertex v₂'
      have hT₂ : H₂.IsTree := hT₁.isTree_deleteVertex_of_degree_eq_one hdeg₁_v₂
      have hv₂'₃' : H₁.Adj v₂' v₃' := hv₂₃
      let v₃'' : {x : {v : W // v ≠ v₁} // x ≠ v₂'} := ⟨v₃', hv₂'₃'.ne'⟩
      have hdeg₂_v₃ : H₂.degree v₃'' = H.degree v₃ - 1 := by
        rw [H₁.degree_deleteVertex_of_adj hv₂'₃', hdeg₁_v₃]
      have hW₂_ge2 : 2 ≤ Fintype.card {x : {v : W // v ≠ v₁} // x ≠ v₂'} := by
        obtain ⟨z, hz⟩ := (H₂.degree_pos_iff_exists_adj v₃'').mp (by omega)
        exact @Fintype.one_lt_card _ _ ⟨⟨v₃'', z, hz.ne⟩⟩
      have hcard₂ := card_subtype_ne_add_one v₂'
      have hdom_le2 : H.dominationNumber ≤ H₂.dominationNumber + 1 :=
        dominationNumber_le_add_one_of_emb v₂
          ⟨fun x ↦ x.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩ (fun _ _ h ↦ h) fun x hx ↦ by
            by_cases hxv₁ : x = v₁
            · exact Or.inr (hxv₁ ▸ hv₁₂)
            · exact Or.inl ⟨⟨⟨x, hxv₁⟩, fun h ↦ hx (congrArg Subtype.val h)⟩, rfl⟩
      by_cases hdeg₃_ge3 : 3 ≤ H.degree v₃
      · have hleaves₂ : H₂.leaves.card = H.leaves.card - 1 := by
          have hne2 : H₁.degree v₃' ≠ 2 := by rw [hdeg₁_v₃]; omega
          have hupd := H₁.card_leaves_deleteVertex_of_degree_eq_one hdeg₁_v₂ hv₂'₃'
            (by rw [hdeg₁_v₃]; omega)
          simp only [hne2, ↓reduceIte] at hupd; rw [hupd, hleaves₁]
        have hih := ih (Fintype.card {x : {v : W // v ≠ v₁} // x ≠ v₂'}) (by omega) rfl
          hT₂ hW₂_ge2
        have hv₁_leaf : 1 ≤ H.leaves.card := Finset.card_pos.mpr ⟨v₁, mem_leaves_iff.mpr hdeg₁⟩
        omega
      · have hdeg₃_eq2 : H.degree v₃ = 2 := by omega
        have hdeg₂_v₃_eq1 : H₂.degree v₃'' = 1 := by rw [hdeg₂_v₃, hdeg₃_eq2]
        have hleaves₂ : H₂.leaves.card = H.leaves.card := by
          have heq2 : H₁.degree v₃' = 2 := by rw [hdeg₁_v₃, hdeg₃_eq2]
          have hupd := H₁.card_leaves_deleteVertex_of_degree_eq_one hdeg₁_v₂ hv₂'₃'
            (by rw [hdeg₁_v₃]; omega)
          simp only [heq2, ↓reduceIte] at hupd; rw [hupd, hleaves₁]
        let H₃ := H₂.deleteVertex v₃''
        have hT₃ : H₃.IsTree := hT₂.isTree_deleteVertex_of_degree_eq_one hdeg₂_v₃_eq1
        have hcard₃ := card_subtype_ne_add_one v₃''
        have hdom_le3 : H.dominationNumber ≤ H₃.dominationNumber + 1 :=
          dominationNumber_le_add_one_of_emb v₂
            ⟨fun y ↦ y.1.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))⟩
            (fun _ _ h ↦ h) fun x hx ↦ by
              by_cases hxv₁ : x = v₁
              · exact Or.inr (hxv₁ ▸ hv₁₂)
              · by_cases hxv₃ : x = v₃
                · exact Or.inr (hxv₃ ▸ hv₂₃.symm)
                · have hx' : (⟨x, hxv₁⟩ : {v : W // v ≠ v₁}) ≠ v₂' := fun h ↦
                    hx (congrArg Subtype.val h)
                  exact Or.inl ⟨⟨⟨⟨x, hxv₁⟩, hx'⟩, fun h ↦ hxv₃ (congrArg (fun z ↦ z.1.1) h)⟩, rfl⟩
        by_cases hW₃_ge2 :
            2 ≤ Fintype.card {y : {x : {v : W // v ≠ v₁} // x ≠ v₂'} // y ≠ v₃''}
        · obtain ⟨v₄'', hv₃₄, _⟩ :=
            (H₂.degree_eq_one_iff_existsUnique_adj (v := v₃'')).mp hdeg₂_v₃_eq1
          have hv₄_ge2 := hT₂.two_le_degree_of_leaf_adj hdeg₂_v₃_eq1 hv₃₄ (by omega)
          have hleaves₃_le : H₃.leaves.card ≤ H₂.leaves.card := by
            rw [H₂.card_leaves_deleteVertex_of_degree_eq_one hdeg₂_v₃_eq1 hv₃₄ hv₄_ge2]
            split_ifs <;> omega
          have hih := ih (Fintype.card {y : {x : {v : W // v ≠ v₁} // x ≠ v₂'} // y ≠ v₃''})
            (by omega) rfl hT₃ hW₃_ge2
          omega
        · have hdom₃_le : H₃.dominationNumber ≤ 1 := H₃.dominationNumber_le_card.trans (by omega)
          have hleaves := hHT.two_le_card_leaves hcardW
          omega

/-- If a finite tree `G` has a vertex `u` with at least two leaf neighbors, then the strict
leaf-domination inequality `3 * γ(G) < |V| + |leaves(G)|` holds. -/
theorem IsTree.three_mul_dominationNumber_lt_of_exists_two_leaf_neighbors [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hT : G.IsTree)
    (hex : ∃ u : V, 2 ≤ (G.neighborFinset u ∩ G.leaves).card) :
    3 * G.dominationNumber < Fintype.card V + G.leaves.card := by
  obtain ⟨u, hu⟩ := hex
  obtain ⟨l, hl_mem, l', hl'_mem, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u ∩ G.leaves).card)
  rw [Finset.mem_inter, mem_neighborFinset, mem_leaves_iff] at hl_mem hl'_mem
  rcases hl_mem with ⟨hul, hdegl⟩
  rcases hl'_mem with ⟨hul', hdegl'⟩
  have hdeg_ge2 : 2 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    refine (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
    rw [mem_neighborFinset]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hul
    · rw [Finset.mem_singleton.mp hz]; exact hul'
  have hcard3 : 3 ≤ Fintype.card V := by
    have hu_not : u ∉ ({l, l'} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hul.ne, hul'.ne⟩
    have hScard : ({u, l, l'} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_pair hne]
    exact hScard ▸ Finset.card_le_univ _
  by_cases hdeg_eq2 : G.degree u = 2
  · have hnbr_eq : G.neighborFinset u = {l, l'} := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
      · by_contra hz_not
        have h3 : 3 ≤ (insert z ({l, l'} : Finset V)).card := by
          rw [Finset.card_insert_of_notMem hz_not, Finset.card_pair hne]
        have hsub : insert z ({l, l'} : Finset V) ⊆ G.neighborFinset u := fun w hw ↦ by
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hz
          · rcases Finset.mem_insert.mp hw with hwl | hw
            · rw [hwl]; exact (G.mem_neighborFinset u l).mpr hul
            · rw [Finset.mem_singleton.mp hw]; exact (G.mem_neighborFinset u l').mpr hul'
        have hle := Finset.card_le_card hsub
        rw [G.card_neighborFinset_eq_degree, hdeg_eq2] at hle; omega
      · rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hdeg_eq2]
    have hu_dom : G.IsDominatingSet (({u} : Finset V) : Set V) :=
        isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ by
      have hxu : x ≠ u := by simpa using hx
      let p := hT.uniquePath u x
      have hp_ne : ¬p.Nil := Walk.not_nil_of_ne hxu.symm
      have hsnd_nbr : p.snd ∈ G.neighborFinset u := (G.mem_neighborFinset u p.snd).mpr
        (p.adj_snd hp_ne)
      rw [hnbr_eq, Finset.mem_insert, Finset.mem_singleton] at hsnd_nbr
      have hdeg_snd : G.degree p.snd = 1 := by
        rcases hsnd_nbr with h | h <;> rw [h] <;> assumption
      have hx_eq := hT.eq_snd_of_degree_snd_eq_one hxu.symm hdeg_snd
      have hadj_ux : G.Adj u x := (congrArg (G.Adj u) hx_eq.symm).mp (p.adj_snd hp_ne)
      exact ⟨u, Finset.mem_singleton_self u, hadj_ux.symm⟩
    have hdom_le1 : G.dominationNumber ≤ 1 :=
      (G.dominationNumber_le_of_isDominatingSet hu_dom).trans_eq (Finset.card_singleton u)
    have hleaves_ge2 := hT.two_le_card_leaves (by omega)
    omega
  · have hT' := hT.isTree_deleteVertex_of_degree_eq_one hdegl
    have hcard' := card_subtype_ne_add_one l
    have hdom_eq : (G.deleteVertex l).dominationNumber = G.dominationNumber :=
      G.dominationNumber_eq_dominationNumber_deleteVertex_of_two_leaf_neighbors hne hdegl hdegl'
        hul.symm hul'.symm
    have hleaves' : (G.deleteVertex l).leaves.card = G.leaves.card - 1 := by
      simpa [hdeg_eq2] using G.card_leaves_deleteVertex_of_degree_eq_one hdegl hul.symm hdeg_ge2
    have hle := hT'.three_mul_dominationNumber_le_card_add_card_leaves (by omega)
    have hleaves_ge2 := hT.two_le_card_leaves (by omega)
    omega

end LeafDominationBound

/-! ### 6. Concrete Witnesses -/

section Witnesses

private lemma dominationNumber_pathGraph_four_eq : (pathGraph 4).dominationNumber = 2 := by
  simpa using dominationNumber_pathGraph 4

/-- Concrete witness: `pathGraph 4` has `2` leaves. -/
theorem card_leaves_pathGraph_four : (pathGraph 4).leaves.card = 2 :=
  card_leaves_pathGraph (by decide)

/-- Sharpness witness for `three_mul_dominationNumber_le_card_add_card_leaves`: `pathGraph 4`
attains equality `3 * γ(P_4) = 4 + 2 = 6`. -/
theorem three_mul_dominationNumber_pathGraph_four :
    3 * (pathGraph 4).dominationNumber = Fintype.card (Fin 4) + (pathGraph 4).leaves.card := by
  rw [dominationNumber_pathGraph_four_eq, card_leaves_pathGraph_four, Fintype.card_fin]

/-- Concrete witness: `pathGraph 6` has domination number `2`. -/
theorem dominationNumber_pathGraph_six : (pathGraph 6).dominationNumber = 2 := by
  simpa using dominationNumber_pathGraph 6

/-- Concrete witness: `clawGraph 3` has domination number `1`. -/
theorem dominationNumber_clawGraph_three : (clawGraph 3).dominationNumber = 1 :=
  dominationNumber_clawGraph 3

/-- Strict inequality witness for `three_mul_dominationNumber_lt_of_exists_two_leaf_neighbors`:
on `clawGraph 3`, `3 * 1 < 4 + 3`. -/
theorem three_mul_dominationNumber_lt_clawGraph_three :
    3 * (clawGraph 3).dominationNumber <
      Fintype.card (Option (Fin 3)) + (clawGraph 3).leaves.card := by
  rw [dominationNumber_clawGraph_three, card_leaves_clawGraph, Fintype.card_option,
    Fintype.card_fin]
  decide

/-- Degree-excess witness on `quartetTree`: `∑_{deg ≥ 3} (deg - 2) = 2 = 4 - 2`. -/
theorem sum_degree_sub_two_quartetTree :
    ∑ v ∈ Finset.univ.filter (fun v : Fin 6 ↦ 3 ≤ quartetTree.degree v),
        (quartetTree.degree v - 2) =
      quartetTree.leaves.card - 2 :=
  isTree_quartetTree.sum_degree_sub_two_eq_card_leaves_sub_two (by decide)

end Witnesses

end SimpleGraph
