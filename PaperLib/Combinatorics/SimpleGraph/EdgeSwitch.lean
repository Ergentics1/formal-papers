module

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.TopologicalIndex.Degree

/-!
# Two-Edge Switching and Rooted-Tree Rewiring

This module develops degree-preserving two-edge switching on simple graphs `G : SimpleGraph V` and
three general tree-preservation theorems for rewiring rooted trees `(T, r)`:

1. **Two-edge switching (`SimpleGraph.edgeSwitch`)**: deleting `{s(u, v), s(w, t)}` and adjoining
   `{s(u, w), s(v, t)}` (suppressing self-loops via `SimpleGraph.fromEdgeSet`), with computable
   `DecidableRel` instance and simplified `@[simp, grind =]` adjacency characterization when
   `u ≠ w` and `v ≠ t`.
2. **Degree invariance, `edgeFinset`, and symmetric edge-weight differences**: under a valid
   four-vertex switch (`u ≠ w`, `u ≠ t`, `v ≠ w`, `v ≠ t`, `G.Adj u v`, `G.Adj w t`, `¬ G.Adj u w`,
   `¬ G.Adj v t`), neighborhood cardinalities and vertex degrees are preserved at every vertex,
   `(G.edgeSwitch u v w t).edgeFinset` equals
   `insert s(u, w) (insert s(v, t) ((G.edgeFinset.erase s(u, v)).erase s(w, t)))`, and both
   `SimpleGraph.symEdgeWeightSum` and `SimpleGraph.edgeDegreeSum` shift by the exact four-term
   alternating difference.
3. **Parent-map edge bijections and rooted-tree preservation (`SimpleGraph.IsTree`)**: exact
   equivalence between `IsTree.IsChild` and `IsTree.rootParent`, bijection `z ↦ s(z, p z)` between
   `{z : V | z ≠ r}` and `(graphOfParentMap p).edgeSet`, and three tree-preserving two-edge
   switches:
   - same-level child swap (`IsTree.edgeSwitch_of_dist_eq_of_isChild`),
   - non-ancestor parent swap (`IsTree.edgeSwitch_of_dist_lt_of_not_isAncestor`),
   - ancestor geodesic path-reversal switch (`IsTree.edgeSwitch_of_isAncestor_of_isChild`).
4. **Concrete six-vertex witnesses and sharpness**: positive witness on a branched tree on `Fin 6`
   preserving `IsTree` and all degrees while strictly shifting the second Zagreb sum by `1`, and a
   sharpness counterexample on the six-vertex path on `Fin 6` showing that `¬ hT.IsAncestor r β α`
   cannot be omitted in `IsTree.edgeSwitch_of_dist_lt_of_not_isAncestor`.

## Main declarations

- `SimpleGraph.edgeSwitch`, `SimpleGraph.edgeSwitch_def`, `SimpleGraph.edgeSwitch_adj_iff`,
  `SimpleGraph.instDecidableRelEdgeSwitchAdj`, `SimpleGraph.edgeSwitch_adj`
- `SimpleGraph.ncard_neighborSet_edgeSwitch`, `SimpleGraph.degree_edgeSwitch`,
  `SimpleGraph.edgeFinset_edgeSwitch`, `SimpleGraph.edgeWeightSum_sub_edgeWeightSum_edgeSwitch`,
  `SimpleGraph.edgeDegreeSum_sub_edgeDegreeSum_edgeSwitch`
- `SimpleGraph.IsTree.isChild_iff_rootParent_eq`, `SimpleGraph.bijOn_sym2_graphOfParentMap`,
  `SimpleGraph.graphOfParentMapEdgeEquiv`, `SimpleGraph.IsTree.edgeSwitch_of_dist_eq_of_isChild`,
  `SimpleGraph.IsTree.edgeSwitch_of_dist_lt_of_not_isAncestor`,
  `SimpleGraph.IsTree.edgeSwitch_of_isAncestor_of_isChild`
- `SimpleGraph.branchedSixParent`, `SimpleGraph.branchedSixTree`,
  `SimpleGraph.isTree_branchedSixTree`, `SimpleGraph.branchedSixTree_edgeSwitch_witness`,
  `SimpleGraph.pathSixParent`, `SimpleGraph.pathSixTree`, `SimpleGraph.isTree_pathSixTree`,
  `SimpleGraph.not_isTree_pathSixTree_edgeSwitch_of_isAncestor`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Two-Edge Switching -/

section Basic

/-- The **two-edge switch** `G.edgeSwitch u v w t` obtained from `G` by deleting the unordered
pairs `s(u, v)` and `s(w, t)` and inserting `s(u, w)` and `s(v, t)` (with self-loops omitted). -/
def edgeSwitch {V : Type*} (G : SimpleGraph V) (u v w t : V) : SimpleGraph V :=
  (G \ SimpleGraph.fromEdgeSet {s(u, v), s(w, t)}) ⊔ SimpleGraph.fromEdgeSet {s(u, w), s(v, t)}

/-- Definitional unfolding of `SimpleGraph.edgeSwitch`. -/
theorem edgeSwitch_def {V : Type*} (G : SimpleGraph V) (u v w t : V) :
    G.edgeSwitch u v w t =
      (G \ SimpleGraph.fromEdgeSet {s(u, v), s(w, t)}) ⊔
        SimpleGraph.fromEdgeSet {s(u, w), s(v, t)} := rfl

/-- Unconditional adjacency characterization of `G.edgeSwitch u v w t`. -/
theorem edgeSwitch_adj_iff {V : Type*} (G : SimpleGraph V) (u v w t a b : V) :
    (G.edgeSwitch u v w t).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(u, v) ∧ s(a, b) ≠ s(w, t)) ∨
        (a ≠ b ∧ (s(a, b) = s(u, w) ∨ s(a, b) = s(v, t))) := by
  rw [edgeSwitch_def, sup_adj, sdiff_adj, fromEdgeSet_adj, fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hab, hnot⟩ | ⟨hor, hne⟩)
    · exact Or.inl ⟨hab, fun h ↦ hnot ⟨Or.inl h, hab.ne⟩, fun h ↦ hnot ⟨Or.inr h, hab.ne⟩⟩
    · exact Or.inr ⟨hne, hor⟩
  · rintro (⟨hab, h1, h2⟩ | ⟨hne, hor⟩)
    · exact Or.inl ⟨hab, by rintro ⟨heq | heq, -⟩; exacts [h1 heq, h2 heq]⟩
    · exact Or.inr ⟨hor, hne⟩

/-- Computable decidability of adjacency in `G.edgeSwitch u v w t`. -/
instance instDecidableRelEdgeSwitchAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v w t : V) : DecidableRel (G.edgeSwitch u v w t).Adj :=
  fun a b ↦ decidable_of_iff' _ (G.edgeSwitch_adj_iff u v w t a b)

/-- Simplified adjacency characterization of `G.edgeSwitch u v w t` when `u ≠ w` and `v ≠ t`. -/
@[simp, grind =] theorem edgeSwitch_adj {V : Type*} (G : SimpleGraph V) {u v w t a b : V}
    (huw : u ≠ w) (hvt : v ≠ t) :
    (G.edgeSwitch u v w t).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(u, v) ∧ s(a, b) ≠ s(w, t)) ∨
        s(a, b) = s(u, w) ∨ s(a, b) = s(v, t) := by
  rw [G.edgeSwitch_adj_iff]
  refine or_congr_right ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huw rfl
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hvt rfl

end Basic

/-! ### 2. Degree Preservation, `edgeFinset`, and Edge-Weight Differences -/

section DegreeAndWeights

private lemma sym2_eq_left_iff {V : Type*} {a x y : V} :
    s(a, x) = s(a, y) ↔ x = y := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨-, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  · rintro rfl; exact Or.inl ⟨rfl, rfl⟩

private lemma sym2_ne_left_iff {V : Type*} {a x y : V} :
    s(a, x) ≠ s(a, y) ↔ x ≠ y :=
  not_congr sym2_eq_left_iff

private lemma sym2_ne_of_ne_both {V : Type*} {a x b c : V} (hb : a ≠ b) (hc : a ≠ c) :
    s(a, x) ≠ s(b, c) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hb rfl
  · exact hc rfl

private lemma edgeSwitch_comm_pairs {V : Type*} (G : SimpleGraph V) (u v w t : V) :
    G.edgeSwitch w t u v = G.edgeSwitch u v w t := by
  rw [edgeSwitch_def, edgeSwitch_def, Set.pair_comm s(w, t) s(u, v),
    Sym2.eq_swap (a := w) (b := u), Sym2.eq_swap (a := t) (b := v)]

private lemma edgeSwitch_swap_ends {V : Type*} (G : SimpleGraph V) (u v w t : V) :
    G.edgeSwitch v u t w = G.edgeSwitch u v w t := by
  rw [edgeSwitch_def, edgeSwitch_def, Sym2.eq_swap (a := v) (b := u),
    Sym2.eq_swap (a := t) (b := w), Set.pair_comm s(v, t) s(u, w)]

private lemma neighborSet_edgeSwitch_first {V : Type*} (G : SimpleGraph V) {u v w t : V}
    (huw : u ≠ w) (hut : u ≠ t) (hvt : v ≠ t) (huv : G.Adj u v) :
    (G.edgeSwitch u v w t).neighborSet u = insert w (G.neighborSet u \ {v}) := by
  have huv_ne : u ≠ v := huv.ne
  ext y
  simp only [mem_neighborSet, G.edgeSwitch_adj huw hvt, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff, sym2_eq_left_iff, sym2_ne_left_iff]
  have h1 : s(u, y) ≠ s(w, t) := sym2_ne_of_ne_both huw hut
  have h2 : s(u, y) ≠ s(v, t) := sym2_ne_of_ne_both huv_ne hut
  constructor
  · rintro (⟨hadj, hnev, -⟩ | rfl | hvt_eq)
    · exact Or.inr ⟨hadj, hnev⟩
    · exact Or.inl rfl
    · exact (h2 hvt_eq).elim
  · rintro (rfl | ⟨hadj, hnev⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨hadj, hnev, h1⟩

private lemma ncard_insert_sdiff_singleton {V : Type*} [Finite V] {S : Set V} {a b : V}
    (ha : a ∈ S) (hb : b ∉ S) : (insert b (S \ {a})).ncard = S.ncard := by
  have hb' : b ∉ S \ {a} := fun h ↦ hb h.1
  have hne0 : S.ncard ≠ 0 := Set.ncard_ne_zero_of_mem ha
  rw [Set.ncard_insert_of_notMem hb', Set.ncard_sdiff_singleton_of_mem ha]
  omega

/-- Under a valid four-vertex switch, every vertex preserves its neighborhood cardinality. -/
theorem ncard_neighborSet_edgeSwitch {V : Type*} [Finite V] (G : SimpleGraph V) {u v w t : V}
    (huw : u ≠ w) (hut : u ≠ t) (hvw : v ≠ w) (hvt : v ≠ t)
    (huv : G.Adj u v) (hwt : G.Adj w t) (hnuw : ¬ G.Adj u w) (hnvt : ¬ G.Adj v t) (x : V) :
    ((G.edgeSwitch u v w t).neighborSet x).ncard = (G.neighborSet x).ncard := by
  by_cases hxu : x = u
  · subst hxu
    rw [G.neighborSet_edgeSwitch_first huw hut hvt huv]
    exact ncard_insert_sdiff_singleton huv hnuw
  by_cases hxv : x = v
  · subst hxv
    rw [← G.edgeSwitch_swap_ends u x w t, G.neighborSet_edgeSwitch_first hvt hvw huw huv.symm]
    exact ncard_insert_sdiff_singleton huv.symm hnvt
  by_cases hxw : x = w
  · subst hxw
    rw [← G.edgeSwitch_comm_pairs u v x t,
      G.neighborSet_edgeSwitch_first huw.symm hvw.symm hvt.symm hwt]
    exact ncard_insert_sdiff_singleton hwt fun h ↦ hnuw h.symm
  by_cases hxt : x = t
  · subst hxt
    rw [← G.edgeSwitch_comm_pairs u v w x, ← G.edgeSwitch_swap_ends w x u v,
      G.neighborSet_edgeSwitch_first hvt.symm hut.symm huw.symm hwt.symm]
    exact ncard_insert_sdiff_singleton hwt.symm fun h ↦ hnvt h.symm
  · have hset : (G.edgeSwitch u v w t).neighborSet x = G.neighborSet x := by
      ext y
      simp only [mem_neighborSet, G.edgeSwitch_adj huw hvt]
      have h1 : s(x, y) ≠ s(u, v) := sym2_ne_of_ne_both hxu hxv
      have h2 : s(x, y) ≠ s(w, t) := sym2_ne_of_ne_both hxw hxt
      have h3 : s(x, y) ≠ s(u, w) := sym2_ne_of_ne_both hxu hxw
      have h4 : s(x, y) ≠ s(v, t) := sym2_ne_of_ne_both hxv hxt
      exact ⟨fun h ↦ h.elim (fun h' ↦ h'.1)
        (fun h' ↦ h'.elim (fun e ↦ (h3 e).elim) (fun e ↦ (h4 e).elim)),
        fun hadj ↦ Or.inl ⟨hadj, h1, h2⟩⟩
    rw [hset]

/-- Under a valid four-vertex switch, every vertex degree is preserved (for any `DecidableRel`
instance on `G.edgeSwitch u v w t`). -/
theorem degree_edgeSwitch {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w t : V} [DecidableRel (G.edgeSwitch u v w t).Adj]
    (huw : u ≠ w) (hut : u ≠ t) (hvw : v ≠ w) (hvt : v ≠ t)
    (huv : G.Adj u v) (hwt : G.Adj w t) (hnuw : ¬ G.Adj u w) (hnvt : ¬ G.Adj v t) (x : V) :
    (G.edgeSwitch u v w t).degree x = G.degree x := by
  rw [← (G.edgeSwitch u v w t).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
    ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, coe_neighborFinset, coe_neighborFinset]
  exact G.ncard_neighborSet_edgeSwitch huw hut hvw hvt huv hwt hnuw hnvt x

/-- Explicit `edgeFinset` formula for a valid four-vertex two-edge switch. -/
theorem edgeFinset_edgeSwitch {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w t : V} [DecidableRel (G.edgeSwitch u v w t).Adj]
    (huw : u ≠ w) (hut : u ≠ t) (hvw : v ≠ w) (hvt : v ≠ t)
    (huv : G.Adj u v) (hwt : G.Adj w t) (hnuw : ¬ G.Adj u w) (hnvt : ¬ G.Adj v t) :
    (G.edgeSwitch u v w t).edgeFinset =
      insert s(u, w) (insert s(v, t) ((G.edgeFinset.erase s(u, v)).erase s(w, t))) := by
  let E₀ : Finset (Sym2 V) := (G.edgeFinset.erase s(u, v)).erase s(w, t)
  let R : Finset (Sym2 V) := insert s(u, w) (insert s(v, t) E₀)
  have hsub : (G.edgeSwitch u v w t).edgeFinset ⊆ R := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [R, E₀, mem_edgeFinset, mem_edgeSet, G.edgeSwitch_adj huw hvt, Finset.mem_insert,
        Finset.mem_erase] at he ⊢
      tauto
  have huv_mem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
  have hwt_mem : s(w, t) ∈ G.edgeFinset.erase s(u, v) :=
    Finset.mem_erase.mpr ⟨sym2_ne_of_ne_both huw.symm hvw.symm, G.mem_edgeFinset.mpr hwt⟩
  have hvt_notMem : s(v, t) ∉ E₀ := fun h ↦
    hnvt (G.mem_edgeFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
  have huw_notMem : s(u, w) ∉ insert s(v, t) E₀ := by
    rw [Finset.mem_insert]
    rintro (heq | h)
    · exact sym2_ne_of_ne_both huv.ne hut heq
    · exact hnuw (G.mem_edgeFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
  have hcardR : #R = #G.edgeFinset := by
    have h1 := Finset.card_erase_add_one huv_mem
    have h2 : #E₀ + 1 = #(G.edgeFinset.erase s(u, v)) := Finset.card_erase_add_one hwt_mem
    have h3 : #(insert s(v, t) E₀) = #E₀ + 1 := Finset.card_insert_of_notMem hvt_notMem
    have h4 : #R = #(insert s(v, t) E₀) + 1 := Finset.card_insert_of_notMem huw_notMem
    omega
  have hcardL : #(G.edgeSwitch u v w t).edgeFinset = #G.edgeFinset := by
    have hd1 := (G.edgeSwitch u v w t).sum_degrees_eq_twice_card_edges
    have hd2 := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ x : V, (G.edgeSwitch u v w t).degree x = ∑ x : V, G.degree x :=
      Finset.sum_congr rfl fun x _ ↦ G.degree_edgeSwitch huw hut hvw hvt huv hwt hnuw hnvt x
    omega
  change (G.edgeSwitch u v w t).edgeFinset = R
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Four-term difference formula for `SimpleGraph.symEdgeWeightSum` under a valid two-edge
switch. -/
theorem edgeWeightSum_sub_edgeWeightSum_edgeSwitch {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w t : V} [DecidableRel (G.edgeSwitch u v w t).Adj]
    (huw : u ≠ w) (hut : u ≠ t) (hvw : v ≠ w) (hvt : v ≠ t)
    (huv : G.Adj u v) (hwt : G.Adj w t) (hnuw : ¬ G.Adj u w) (hnvt : ¬ G.Adj v t)
    (f : V → V → ℝ) (hf : ∀ a b, f a b = f b a) :
    G.symEdgeWeightSum f hf - (G.edgeSwitch u v w t).symEdgeWeightSum f hf =
      f u v + f w t - f u w - f v t := by
  rw [G.edgeWeightSum_def, (G.edgeSwitch u v w t).edgeWeightSum_def]
  let EG : Finset (Sym2 V) := G.edgeFinset
  let EG' : Finset (Sym2 V) := (G.edgeSwitch u v w t).edgeFinset
  have hmemG : ∀ e, e ∈ EG ↔ e ∈ G.edgeSet := fun _ ↦ G.mem_edgeFinset
  have hmemG' : ∀ e, e ∈ EG' ↔ e ∈ (G.edgeSwitch u v w t).edgeSet :=
    fun _ ↦ (G.edgeSwitch u v w t).mem_edgeFinset
  let g : Sym2 V → ℝ := Sym2.lift ⟨f, hf⟩
  change (∑ e ∈ EG, g e) - (∑ e ∈ EG', g e) = _
  classical
  let E₀ : Finset (Sym2 V) := (EG.erase s(u, v)).erase s(w, t)
  have hEG' : EG' = insert s(u, w) (insert s(v, t) E₀) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [E₀, hmemG', hmemG, mem_edgeSet, G.edgeSwitch_adj huw hvt, Finset.mem_insert,
        Finset.mem_erase]
      tauto
  have huv_mem : s(u, v) ∈ EG := (hmemG _).mpr huv
  have hwt_mem : s(w, t) ∈ EG.erase s(u, v) :=
    Finset.mem_erase.mpr ⟨sym2_ne_of_ne_both huw.symm hvw.symm, (hmemG _).mpr hwt⟩
  have hvt_notMem : s(v, t) ∉ E₀ := fun h ↦
    hnvt ((hmemG _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
  have huw_notMem : s(u, w) ∉ insert s(v, t) E₀ := by
    rw [Finset.mem_insert]
    rintro (heq | h)
    · exact sym2_ne_of_ne_both huv.ne hut heq
    · exact hnuw ((hmemG _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
  have hsumG : ∑ e ∈ EG, g e = (∑ e ∈ E₀, g e) + f w t + f u v := by
    have h1 : (∑ e ∈ EG.erase s(u, v), g e) + f u v = ∑ e ∈ EG, g e :=
      Finset.sum_erase_add EG g huv_mem
    have h2 : (∑ e ∈ E₀, g e) + f w t = ∑ e ∈ EG.erase s(u, v), g e :=
      Finset.sum_erase_add (EG.erase s(u, v)) g hwt_mem
    linarith
  have hsumG' : ∑ e ∈ EG', g e = f u w + (f v t + ∑ e ∈ E₀, g e) := by
    rw [hEG', Finset.sum_insert huw_notMem, Finset.sum_insert hvt_notMem]
    rfl
  rw [hsumG, hsumG']
  linarith

/-- Four-term difference formula for `SimpleGraph.edgeDegreeSum` under a valid two-edge switch. -/
theorem edgeDegreeSum_sub_edgeDegreeSum_edgeSwitch {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w t : V} [DecidableRel (G.edgeSwitch u v w t).Adj]
    (huw : u ≠ w) (hut : u ≠ t) (hvw : v ≠ w) (hvt : v ≠ t)
    (huv : G.Adj u v) (hwt : G.Adj w t) (hnuw : ¬ G.Adj u w) (hnvt : ¬ G.Adj v t)
    (φ : ℕ → ℕ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    G.edgeDegreeSum φ hφ - (G.edgeSwitch u v w t).edgeDegreeSum φ hφ =
      φ (G.degree u) (G.degree v) + φ (G.degree w) (G.degree t) -
        φ (G.degree u) (G.degree w) - φ (G.degree v) (G.degree t) := by
  rw [G.edgeDegreeSum_def, (G.edgeSwitch u v w t).edgeDegreeSum_def]
  have hdeg : ∀ a : V, (G.edgeSwitch u v w t).degree a = G.degree a :=
    G.degree_edgeSwitch huw hut hvw hvt huv hwt hnuw hnvt
  have hcongr :
      (G.edgeSwitch u v w t).symEdgeWeightSum
        (fun a b ↦ φ ((G.edgeSwitch u v w t).degree a) ((G.edgeSwitch u v w t).degree b))
        (fun _ _ ↦ hφ _ _) =
      (G.edgeSwitch u v w t).symEdgeWeightSum
        (fun a b ↦ φ (G.degree a) (G.degree b)) (fun _ _ ↦ hφ _ _) :=
    (G.edgeSwitch u v w t).edgeWeightSum_congr _ _ fun a b _ ↦ by rw [hdeg a, hdeg b]
  rw [hcongr]
  exact G.edgeWeightSum_sub_edgeWeightSum_edgeSwitch huw hut hvw hvt huv hwt hnuw hnvt
    (fun a b ↦ φ (G.degree a) (G.degree b)) (fun _ _ ↦ hφ _ _)

end DegreeAndWeights

/-! ### 3. Parent-Map Edge Bijections and Rooted-Tree Preservation -/

section RootedTreeRewiring

/-- Bridge between `IsTree.IsChild` and `IsTree.rootParent` in a rooted tree `(T, r)`. -/
theorem IsTree.isChild_iff_rootParent_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r u v : V) : hT.IsChild r u v ↔ v ≠ r ∧ hT.rootParent r v = u := by
  rw [hT.isChild_iff_adj_and_dist_eq]
  constructor
  · rintro ⟨hadj, hdist⟩
    have hv : v ≠ r := fun h ↦ by subst h; rw [dist_self] at hdist; omega
    refine ⟨hv, (hT.rootParent_eq_iff r v u).mpr (Or.inr ⟨hv, hadj.symm, ?_⟩)⟩
    rw [dist_comm (u := u) (v := r), dist_comm (u := v) (v := r), hdist]
    omega
  · rintro ⟨hv, rfl⟩
    refine ⟨(hT.adj_rootParent_of_ne hv).symm, ?_⟩
    have hstep := hT.dist_rootParent_add_one (r := r) hv
    rw [dist_comm (u := hT.rootParent r v) (v := r), dist_comm (u := v) (v := r)] at hstep
    omega

private lemma parentMap_ne_self_of_ne_root {V : Type*} {r z : V} {p : V → V}
    (hp : ∀ v : V, ∃ k, p^[k] v = r) (hz : z ≠ r) : p z ≠ z := by
  intro heq
  obtain ⟨k, hk⟩ := hp z
  have hfix : ∀ m, p^[m] z = z := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, heq, ih]
  exact hz ((hfix k).symm.trans hk)

/-- If `p : V → V` fixes `r` and reaches `r` from every vertex under iteration, then
`z ↦ s(z, p z)` bijects `{z : V | z ≠ r}` onto `(graphOfParentMap p).edgeSet`. -/
theorem bijOn_sym2_graphOfParentMap {V : Type*} {r : V} {p : V → V}
    (hp0 : p r = r) (hp : ∀ v : V, ∃ k, p^[k] v = r) :
    Set.BijOn (fun z ↦ s(z, p z)) {z : V | z ≠ r} (graphOfParentMap p).edgeSet := by
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun e he ↦ ?_⟩
  · rw [mem_edgeSet, graphOfParentMap_adj]
    exact ⟨(parentMap_ne_self_of_ne_root hp hz).symm, Or.inl rfl⟩
  · rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      obtain ⟨k, hk⟩ := hp z₁
      have htwo : ∀ m, p^[m] z₁ = z₁ ∨ p^[m] z₁ = z₂ := fun m ↦ by
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with hm | hm
          · rw [hm, h2]; exact Or.inr rfl
          · rw [hm, ← h1]; exact Or.inl rfl
      rcases htwo k with hk1 | hk2
      · exact hz₁ (hk1.symm.trans hk)
      · exact hz₂ (hk2.symm.trans hk)
  · induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, graphOfParentMap_adj] at he
      rcases he with ⟨hab, rfl | rfl⟩
      · refine ⟨a, fun har ↦ hab (by rw [har, hp0]), rfl⟩
      · refine ⟨b, fun hbr ↦ hab (by rw [hbr, hp0]), Sym2.eq_swap⟩

/-- Canonical bijection between `{z : V // z ≠ r}` and `(graphOfParentMap p).edgeSet` for any
parent map `p` fixing `r` whose iterates reach `r`. -/
noncomputable def graphOfParentMapEdgeEquiv {V : Type*} {r : V} {p : V → V}
    (hp0 : p r = r) (hp : ∀ v : V, ∃ k, p^[k] v = r) :
    {z : V // z ≠ r} ≃ (graphOfParentMap p).edgeSet :=
  (bijOn_sym2_graphOfParentMap hp0 hp).equiv

@[simp] theorem graphOfParentMapEdgeEquiv_apply_coe {V : Type*} {r : V} {p : V → V}
    (hp0 : p r = r) (hp : ∀ v : V, ∃ k, p^[k] v = r) (z : {z : V // z ≠ r}) :
    (graphOfParentMapEdgeEquiv hp0 hp z : Sym2 V) = s(z.1, p z.1) := rfl

private lemma IsTree.graphOfParentMap_rootParent_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) : graphOfParentMap (hT.rootParent r) = T := by
  ext u v
  rw [graphOfParentMap_adj, ← hT.adj_iff_rootParent r u v]

private lemma graphOfParentMap_eq_edgeSwitch {V : Type*} {r u v w t : V} {p q : V → V}
    (hp0 : p r = r) (hp : ∀ x : V, ∃ k, p^[k] x = r)
    (hq0 : q r = r) (hq : ∀ x : V, ∃ k, q^[k] x = r)
    (huw : u ≠ w) (hvt : v ≠ t)
    {S : Set V} {Emid : Set (Sym2 V)}
    (hrS : r ∉ S)
    (hqp : ∀ z, z ∉ S → q z = p z)
    (hSp : (fun z ↦ s(z, p z)) '' S = Emid ∪ {s(u, v), s(w, t)})
    (hdisj : Disjoint Emid {s(u, v), s(w, t)})
    (hSq : (fun z ↦ s(z, q z)) '' S = Emid ∪ {s(u, w), s(v, t)}) :
    graphOfParentMap q = (graphOfParentMap p).edgeSwitch u v w t := by
  let NR : Set V := {z : V | z ≠ r}
  let fp : V → Sym2 V := fun z ↦ s(z, p z)
  let fq : V → Sym2 V := fun z ↦ s(z, q z)
  have hbp := bijOn_sym2_graphOfParentMap hp0 hp
  have hbq := bijOn_sym2_graphOfParentMap hq0 hq
  have hbp_im : fp '' NR = (graphOfParentMap p).edgeSet := hbp.image_eq
  have hbq_im : fq '' NR = (graphOfParentMap q).edgeSet := hbq.image_eq
  have hSNR : S ⊆ NR := fun z hz hzr ↦ hrS (hzr ▸ hz)
  have hNR_eq : NR = (NR \ S) ∪ S := (Set.sdiff_union_of_subset hSNR).symm
  let A : Set (Sym2 V) := fp '' (NR \ S)
  have hAq : fq '' (NR \ S) = A :=
    Set.image_congr fun z hz ↦ by dsimp only [fq, fp]; rw [hqp z hz.2]
  have hEp : (graphOfParentMap p).edgeSet = (A ∪ Emid) ∪ {s(u, v), s(w, t)} := by
    rw [← hbp_im, hNR_eq, Set.image_union, hSp, Set.union_assoc]
  have hEq : (graphOfParentMap q).edgeSet = (A ∪ Emid) ∪ {s(u, w), s(v, t)} := by
    rw [← hbq_im, hNR_eq, Set.image_union, hAq, hSq, Set.union_assoc]
  have hA_disj : Disjoint A (Emid ∪ {s(u, v), s(w, t)}) := by
    rw [← hSp, Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hz12 : z₁ = z₂ := hbp.injOn hz₁.1 (hSNR hz₂) heq.symm
    exact hz₁.2 (hz12 ▸ hz₂)
  have huv_not : s(u, v) ∉ A ∪ Emid := by
    rintro (hA | hE)
    · exact Set.disjoint_left.mp hA_disj hA (Or.inr (Or.inl rfl))
    · exact Set.disjoint_left.mp hdisj hE (Or.inl rfl)
  have hwt_not : s(w, t) ∉ A ∪ Emid := by
    rintro (hA | hE)
    · exact Set.disjoint_left.mp hA_disj hA (Or.inr (Or.inr rfl))
    · exact Set.disjoint_left.mp hdisj hE (Or.inr rfl)
  ext a b
  rw [← mem_edgeSet, hEq, edgeSwitch_adj _ huw hvt, ← mem_edgeSet, hEp]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hAE | h1 | h2)
    · exact Or.inl ⟨Or.inl hAE, fun h ↦ huv_not (h ▸ hAE), fun h ↦ hwt_not (h ▸ hAE)⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · rintro (⟨hAE | h1 | h2, hne1, hne2⟩ | h1 | h2)
    · exact Or.inl hAE
    · exact (hne1 h1).elim
    · exact (hne2 h2).elim
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)

private lemma IsTree.isAncestor_of_isAncestor_rootParent {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r u v : V} (h : hT.IsAncestor r u (hT.rootParent r v)) :
    hT.IsAncestor r u v := by
  rcases eq_or_ne v r with rfl | hv
  · simpa [hT.rootParent_self] using h
  · exact hT.isAncestor_trans h ((hT.isChild_iff_rootParent_eq r _ v).mpr ⟨hv, rfl⟩).isAncestor

private lemma IsTree.isAncestor_iterate_rootParent {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (k : ℕ) (v : V) :
    hT.IsAncestor r ((hT.rootParent r)^[k] v) v := by
  induction k generalizing v with
  | zero => exact hT.isAncestor_refl r v
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact hT.isAncestor_of_isAncestor_rootParent (ih (hT.rootParent r v))

private lemma IsTree.iterate_eq_rootParent_of_notMem {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} {S : Set V} {q : V → V}
    (hqp : ∀ z, z ∉ S → q z = hT.rootParent r z) {u : V}
    (havoid : ∀ s ∈ S, ¬ hT.IsAncestor r s u) (k : ℕ) :
    q^[k] u = (hT.rootParent r)^[k] u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact hqp _ fun hs ↦ havoid _ hs (hT.isAncestor_iterate_rootParent r k u)

private lemma IsTree.exists_iterate_eq_of_mem_set {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} {S : Set V} {q : V → V}
    (hqp : ∀ z, z ∉ S → q z = hT.rootParent r z)
    (hS : ∀ s ∈ S, ∃ k, q^[k] s = r) (v : V) : ∃ k, q^[k] v = r := by
  suffices ∀ n v, T.dist v r = n → ∃ k, q^[k] v = r from this (T.dist v r) v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    by_cases huS : u ∈ S
    · exact hS u huS
    · rcases eq_or_ne u r with rfl | hur
      · exact ⟨0, rfl⟩
      · have hstep := hT.dist_rootParent_add_one (r := r) hur
        obtain ⟨k, hk⟩ := ih (T.dist (hT.rootParent r u) r) (by omega) (hT.rootParent r u) rfl
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hqp u huS, hk]⟩

private lemma IsTree.treeParent_eq_rootParent {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : hT.treeParent r v = hT.rootParent r v := by
  rcases eq_or_ne v r with rfl | hv
  · rw [hT.treeParent_root, hT.rootParent_self]
  · exact (hT.treeParent_eq_iff hv).mpr
      ((hT.isChild_iff_rootParent_eq r _ v).mpr ⟨hv, rfl⟩)

private lemma IsTree.iterate_rootParent_eq_of_isAncestor {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r u v : V} (h : hT.IsAncestor r u v) :
    (hT.rootParent r)^[T.dist u v] v = u := by
  suffices ∀ k v, hT.IsAncestor r u v → T.dist u v = k → (hT.rootParent r)^[k] v = u from
    this (T.dist u v) v h rfl
  intro k
  induction k with
  | zero =>
    intro w _ hw0
    exact (hT.connected.dist_eq_zero_iff.mp hw0).symm
  | succ k ih =>
    intro w hanc hdist
    have huw : u ≠ w := fun heq ↦ by subst heq; rw [dist_self] at hdist; omega
    have hwr : w ≠ r := fun heq ↦ by
      subst heq
      exact huw (hT.isAncestor_root_iff.mp hanc)
    have hanc_p : hT.IsAncestor r u (hT.rootParent r w) := by
      rw [← hT.treeParent_eq_rootParent r w]
      exact ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hwr).mp hanc).resolve_left huw
    have hd1 := hT.isAncestor_iff_dist_add_dist_eq.mp hanc
    have hd2 := hT.isAncestor_iff_dist_add_dist_eq.mp hanc_p
    have hd3 := hT.dist_rootParent_add_one (r := r) hwr
    rw [dist_comm (u := hT.rootParent r w) (v := r), dist_comm (u := w) (v := r)] at hd3
    rw [Function.iterate_succ_apply]
    exact ih (hT.rootParent r w) hanc_p (by omega)

private lemma IsTree.not_isAncestor_of_dist_lt {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r u v : V} (hlt : T.dist r v < T.dist r u) : ¬ hT.IsAncestor r u v :=
  fun h ↦ by
    have hle := hT.vertexLength_le_of_isAncestor h
    rw [vertexLength_def, vertexLength_def] at hle; omega

/-- **Same-level child swap**: in a rooted tree `(T, r)`, if `α ≠ β` lie at equal distance from
`r` with children `γ` of `α` and `δ` of `β`, then switching `{α, γ}` and `{δ, β}` to `{α, δ}` and
`{γ, β}` is a valid four-vertex switch that preserves `IsTree`. -/
theorem IsTree.edgeSwitch_of_dist_eq_of_isChild {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r α β γ δ : V} (hdist : T.dist r α = T.dist r β) (hne : α ≠ β)
    (hγ : hT.IsChild r α γ) (hδ : hT.IsChild r β δ) :
    α ≠ δ ∧ α ≠ β ∧ γ ≠ δ ∧ γ ≠ β ∧
      T.Adj α γ ∧ T.Adj δ β ∧ ¬ T.Adj α δ ∧ ¬ T.Adj γ β ∧
      (T.edgeSwitch α γ δ β).IsTree := by
  classical
  obtain ⟨hαγ, hdγ⟩ := hT.isChild_iff_adj_and_dist_eq.mp hγ
  obtain ⟨hβδ, hdδ⟩ := hT.isChild_iff_adj_and_dist_eq.mp hδ
  obtain ⟨hγr, hpγ⟩ := (hT.isChild_iff_rootParent_eq r α γ).mp hγ
  obtain ⟨hδr, hpδ⟩ := (hT.isChild_iff_rootParent_eq r β δ).mp hδ
  have hαδ_ne : α ≠ δ := fun h ↦ by subst h; omega
  have hγδ_ne : γ ≠ δ := fun h ↦ hne (hpγ.symm.trans (h ▸ hpδ))
  have hγβ_ne : γ ≠ β := fun h ↦ by subst h; omega
  have hnαδ : ¬ T.Adj α δ := fun hadj ↦ by
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hc
    · exact hne (hc.unique_parent hδ)
    · have := (hT.isChild_iff_adj_and_dist_eq.mp hc).2; omega
  have hnγβ : ¬ T.Adj γ β := fun hadj ↦ by
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hc
    · have := (hT.isChild_iff_adj_and_dist_eq.mp hc).2; omega
    · exact hne (hγ.unique_parent hc)
  refine ⟨hαδ_ne, hne, hγδ_ne, hγβ_ne, hαγ, hβδ.symm, hnαδ, hnγβ, ?_⟩
  let p := hT.rootParent r
  let S : Set V := {γ, δ}
  let q : V → V := fun z ↦ if z = γ then β else if z = δ then α else p z
  have hrS : r ∉ S := by rintro (rfl | rfl); exacts [hγr rfl, hδr rfl]
  have hq0 : q r = r := by simp [q, hγr.symm, hδr.symm, p]
  have hqp : ∀ z, z ∉ S → q z = p z := fun z hz ↦ by
    have hz1 : z ≠ γ := fun h ↦ hz (Or.inl h)
    have hz2 : z ≠ δ := fun h ↦ hz (Or.inr h)
    simp [q, hz1, hz2]
  have havoid_α : ∀ s ∈ S, ¬ hT.IsAncestor r s α := by
    rintro s (hs | hs) <;> subst s <;> exact hT.not_isAncestor_of_dist_lt (by omega)
  have havoid_β : ∀ s ∈ S, ¬ hT.IsAncestor r s β := by
    rintro s (hs | hs) <;> subst s <;> exact hT.not_isAncestor_of_dist_lt (by omega)
  have hq_reach : ∀ v, ∃ k, q^[k] v = r := by
    refine hT.exists_iterate_eq_of_mem_set hqp ?_
    rintro s (hs | hs) <;> subst s
    · refine ⟨T.dist β r + 1, ?_⟩
      rw [Function.iterate_succ_apply, show q γ = β by simp [q],
        hT.iterate_eq_rootParent_of_notMem hqp havoid_β, hT.iterate_rootParent_dist]
    · refine ⟨T.dist α r + 1, ?_⟩
      rw [Function.iterate_succ_apply, show q δ = α by simp [q, hγδ_ne.symm],
        hT.iterate_eq_rootParent_of_notMem hqp havoid_α, hT.iterate_rootParent_dist]
  have hSp : (fun z ↦ s(z, p z)) '' S = ∅ ∪ {s(α, γ), s(δ, β)} := by
    simp [S, p, hpγ, hpδ, Sym2.eq_swap]
  have hSq : (fun z ↦ s(z, q z)) '' S = ∅ ∪ {s(α, δ), s(γ, β)} := by
    ext e; simp [S, q, hγδ_ne.symm, Sym2.eq_swap, or_comm]
  have heq : graphOfParentMap q = T.edgeSwitch α γ δ β := by
    rw [← hT.graphOfParentMap_rootParent_eq r]
    exact graphOfParentMap_eq_edgeSwitch (hT.rootParent_self r)
      (fun x ↦ ⟨T.dist x r, hT.iterate_rootParent_dist r x⟩)
      hq0 hq_reach hαδ_ne hγβ_ne hrS hqp hSp (Set.empty_disjoint _) hSq
  exact heq ▸ isTree_graphOfParentMap hq0 hq_reach

/-- **Non-ancestor parent swap**: in a rooted tree `(T, r)`, if `T.dist r β < T.dist r α`, `β` is a
child of `γ`, `α` is a child of `δ`, and `β` is not an ancestor of `α`, then switching `{α, δ}` and
`{γ, β}` to `{α, γ}` and `{δ, β}` is a valid four-vertex switch that preserves `IsTree`. -/
theorem IsTree.edgeSwitch_of_dist_lt_of_not_isAncestor {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r α β γ δ : V} (hdist : T.dist r β < T.dist r α)
    (hβ : hT.IsChild r γ β) (hα : hT.IsChild r δ α) (hnanc : ¬ hT.IsAncestor r β α) :
    α ≠ γ ∧ α ≠ β ∧ δ ≠ γ ∧ δ ≠ β ∧
      T.Adj α δ ∧ T.Adj γ β ∧ ¬ T.Adj α γ ∧ ¬ T.Adj δ β ∧
      (T.edgeSwitch α δ γ β).IsTree := by
  classical
  obtain ⟨hγβ, hdβ⟩ := hT.isChild_iff_adj_and_dist_eq.mp hβ
  obtain ⟨hδα, hdα⟩ := hT.isChild_iff_adj_and_dist_eq.mp hα
  obtain ⟨hβr, hpβ⟩ := (hT.isChild_iff_rootParent_eq r γ β).mp hβ
  obtain ⟨hαr, hpα⟩ := (hT.isChild_iff_rootParent_eq r δ α).mp hα
  have hαγ_ne : α ≠ γ := fun h ↦ by subst h; omega
  have hαβ_ne : α ≠ β := fun h ↦ by subst h; omega
  have hδγ_ne : δ ≠ γ := fun h ↦ by subst h; omega
  have hδβ_ne : δ ≠ β := fun h ↦ hnanc (h ▸ hα.isAncestor)
  have hnαγ : ¬ T.Adj α γ := fun hadj ↦ by
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hc <;>
      { have := (hT.isChild_iff_adj_and_dist_eq.mp hc).2; omega }
  have hnδβ : ¬ T.Adj δ β := fun hadj ↦ by
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hc
    · have := (hT.isChild_iff_adj_and_dist_eq.mp hc).2; omega
    · exact hnanc (hT.isAncestor_trans hc.isAncestor hα.isAncestor)
  refine ⟨hαγ_ne, hαβ_ne, hδγ_ne, hδβ_ne, hδα.symm, hγβ, hnαγ, hnδβ, ?_⟩
  let p := hT.rootParent r
  let S : Set V := {α, β}
  let q : V → V := fun z ↦ if z = α then γ else if z = β then δ else p z
  have hrS : r ∉ S := by rintro (rfl | rfl); exacts [hαr rfl, hβr rfl]
  have hq0 : q r = r := by simp [q, hαr.symm, hβr.symm, p]
  have hqp : ∀ z, z ∉ S → q z = p z := fun z hz ↦ by
    have hz1 : z ≠ α := fun h ↦ hz (Or.inl h)
    have hz2 : z ≠ β := fun h ↦ hz (Or.inr h)
    simp [q, hz1, hz2]
  have havoid_γ : ∀ s ∈ S, ¬ hT.IsAncestor r s γ := by
    rintro s (hs | hs) <;> subst s <;> exact hT.not_isAncestor_of_dist_lt (by omega)
  have havoid_δ : ∀ s ∈ S, ¬ hT.IsAncestor r s δ := by
    rintro s (hs | hs) hanc <;> subst s
    · exact hT.not_isAncestor_of_dist_lt (by omega) hanc
    · exact hnanc (hT.isAncestor_trans hanc hα.isAncestor)
  have hq_reach : ∀ v, ∃ k, q^[k] v = r := by
    refine hT.exists_iterate_eq_of_mem_set hqp ?_
    rintro s (hs | hs) <;> subst s
    · refine ⟨T.dist γ r + 1, ?_⟩
      rw [Function.iterate_succ_apply, show q α = γ by simp [q],
        hT.iterate_eq_rootParent_of_notMem hqp havoid_γ, hT.iterate_rootParent_dist]
    · refine ⟨T.dist δ r + 1, ?_⟩
      rw [Function.iterate_succ_apply, show q β = δ by simp [q, hαβ_ne.symm],
        hT.iterate_eq_rootParent_of_notMem hqp havoid_δ, hT.iterate_rootParent_dist]
  have hSp : (fun z ↦ s(z, p z)) '' S = ∅ ∪ {s(α, δ), s(γ, β)} := by
    simp [S, p, hpα, hpβ, Sym2.eq_swap]
  have hSq : (fun z ↦ s(z, q z)) '' S = ∅ ∪ {s(α, γ), s(δ, β)} := by
    ext e; simp [S, q, hαβ_ne.symm, Sym2.eq_swap]
  have heq : graphOfParentMap q = T.edgeSwitch α δ γ β := by
    rw [← hT.graphOfParentMap_rootParent_eq r]
    exact graphOfParentMap_eq_edgeSwitch (hT.rootParent_self r)
      (fun x ↦ ⟨T.dist x r, hT.iterate_rootParent_dist r x⟩)
      hq0 hq_reach hαγ_ne hδβ_ne hrS hqp hSp (Set.empty_disjoint _) hSq
  exact heq ▸ isTree_graphOfParentMap hq0 hq_reach

/-- **Ancestor path-reversal switch**: in a rooted tree `(T, r)`, if `β` is a strict ancestor of
`α` (`β ≠ α`), `β` is a child of `γ`, and `ε` is a child of `α`, then switching `{α, ε}` and
`{γ, β}` to `{α, γ}` and `{ε, β}` is a valid four-vertex switch that preserves `IsTree`. -/
theorem IsTree.edgeSwitch_of_isAncestor_of_isChild {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r α β γ ε : V} (hanc : hT.IsAncestor r β α) (hne : β ≠ α)
    (hβ : hT.IsChild r γ β) (hε : hT.IsChild r α ε) :
    α ≠ γ ∧ α ≠ β ∧ ε ≠ γ ∧ ε ≠ β ∧
      T.Adj α ε ∧ T.Adj γ β ∧ ¬ T.Adj α γ ∧ ¬ T.Adj ε β ∧
      (T.edgeSwitch α ε γ β).IsTree := by
  classical
  obtain ⟨hγβ, hdβ⟩ := hT.isChild_iff_adj_and_dist_eq.mp hβ
  obtain ⟨hαε, hdε⟩ := hT.isChild_iff_adj_and_dist_eq.mp hε
  obtain ⟨hβr, hpβ⟩ := (hT.isChild_iff_rootParent_eq r γ β).mp hβ
  obtain ⟨hεr, hpε⟩ := (hT.isChild_iff_rootParent_eq r α ε).mp hε
  have hd_add : T.dist r β + T.dist β α = T.dist r α :=
    hT.isAncestor_iff_dist_add_dist_eq.mp hanc
  let m : ℕ := T.dist β α
  have hm_pos : 0 < m := hT.connected.pos_dist_of_ne hne
  have hd_lt : T.dist r β < T.dist r α := by change T.dist r β + m = T.dist r α at hd_add; omega
  have hαγ_ne : α ≠ γ := fun h ↦ by subst h; omega
  have hαβ_ne : α ≠ β := hne.symm
  have hεγ_ne : ε ≠ γ := fun h ↦ by subst h; omega
  have hεβ_ne : ε ≠ β := fun h ↦ by subst h; omega
  have hnαγ : ¬ T.Adj α γ := fun hadj ↦ by
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hc <;>
      { have := (hT.isChild_iff_adj_and_dist_eq.mp hc).2; omega }
  have hnεβ : ¬ T.Adj ε β := fun hadj ↦ by
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hc <;>
      { have := (hT.isChild_iff_adj_and_dist_eq.mp hc).2; omega }
  refine ⟨hαγ_ne, hαβ_ne, hεγ_ne, hεβ_ne, hαε, hγβ, hnαγ, hnεβ, ?_⟩
  let p := hT.rootParent r
  have hpβ' : p β = γ := hpβ
  have hpε' : p ε = α := hpε
  let x : ℕ → V := fun i ↦ p^[i] α
  have hx0 : x 0 = α := rfl
  have hxm : x m = β := hT.iterate_rootParent_eq_of_isAncestor hanc
  have hx_dist : ∀ i ≤ m, T.dist r (x i) + i = T.dist r α := by
    intro i hi
    induction i with
    | zero => simp [x]
    | succ i ih =>
      have hi' := ih (by omega)
      have hxir : x i ≠ r := fun h ↦ by rw [h, dist_self] at hi'; omega
      have hstep := hT.dist_rootParent_add_one (r := r) hxir
      rw [dist_comm (u := hT.rootParent r (x i)) (v := r), dist_comm (u := x i) (v := r)] at hstep
      change T.dist r (p (x i)) + 1 = T.dist r (x i) at hstep
      have hsucc : x (i + 1) = p (x i) := Function.iterate_succ_apply' p i α
      rw [hsucc]; omega
  have hx_inj : ∀ {i j}, i ≤ m → j ≤ m → x i = x j → i = j := fun {i j} hi hj heq ↦ by
    have h1 := hx_dist i hi; have h2 := hx_dist j hj; rw [heq] at h1; omega
  have hx_ne_ε : ∀ i ≤ m, x i ≠ ε := fun i hi h ↦ by have := hx_dist i hi; rw [h] at this; omega
  have hx_ne_r : ∀ i ≤ m, x i ≠ r := fun i hi h ↦ by
    have := hx_dist i hi; rw [h, dist_self] at this; omega
  let S : Set V := {z : V | (∃ i ≤ m, x i = z) ∨ z = ε}
  let q : V → V := fun z ↦
    if z = α then γ else if z = ε then β
    else if h : ∃ j < m, x (j + 1) = z then x (Classical.choose h) else p z
  have hq_α : q α = γ := by simp [q]
  have hq_ε : q ε = β := by simp [q, hαε.ne.symm]
  have hq_step : ∀ j < m, q (x (j + 1)) = x j := fun j hj ↦ by
    have hne_α : x (j + 1) ≠ α := fun h ↦ by
      have := hx_inj (by omega) (Nat.zero_le m) (h.trans hx0.symm); omega
    have hne_ε : x (j + 1) ≠ ε := hx_ne_ε (j + 1) (by omega)
    have hex : ∃ j' < m, x (j' + 1) = x (j + 1) := ⟨j, hj, rfl⟩
    simp only [q, hne_α, hne_ε, ↓reduceIte, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    exact congrArg x (Nat.succ.inj (hx_inj (by omega) (by omega) hspec.2))
  have hrS : r ∉ S := by
    rintro (⟨i, hi, hi_eq⟩ | hrε); exacts [hx_ne_r i hi hi_eq, hεr hrε.symm]
  have hqp : ∀ z, z ∉ S → q z = p z := fun z hz ↦ by
    have hzα : z ≠ α := fun h ↦ hz (Or.inl ⟨0, Nat.zero_le m, h.symm⟩)
    have hzε : z ≠ ε := fun h ↦ hz (Or.inr h)
    have hzj : ¬ ∃ j < m, x (j + 1) = z := fun ⟨j, hj, h⟩ ↦ hz (Or.inl ⟨j + 1, by omega, h⟩)
    simp [q, hzα, hzε, hzj]
  have hq0 : q r = r := (hqp r hrS).trans (hT.rootParent_self r)
  have havoid_γ : ∀ s ∈ S, ¬ hT.IsAncestor r s γ := by
    rintro s (⟨i, hi, rfl⟩ | hsε)
    · have := hx_dist i hi; exact hT.not_isAncestor_of_dist_lt (by omega)
    · subst s; exact hT.not_isAncestor_of_dist_lt (by omega)
  have hq_x_reach : ∀ i ≤ m, ∃ k, q^[k] (x i) = r := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨T.dist γ r + 1, ?_⟩
      rw [hx0, Function.iterate_succ_apply, hq_α,
        hT.iterate_eq_rootParent_of_notMem hqp havoid_γ, hT.iterate_rootParent_dist]
    | succ j ih =>
      obtain ⟨k, hk⟩ := ih (by omega)
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hq_step j (by omega), hk]⟩
  have hq_reach : ∀ v, ∃ k, q^[k] v = r := by
    refine hT.exists_iterate_eq_of_mem_set hqp ?_
    rintro s (⟨i, hi, rfl⟩ | hsε)
    · exact hq_x_reach i hi
    · subst s
      obtain ⟨k, hk⟩ := hq_x_reach m le_rfl
      rw [hxm] at hk
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hq_ε, hk]⟩
  let Emid : Set (Sym2 V) := {e : Sym2 V | ∃ j < m, e = s(x j, x (j + 1))}
  have hpx_step : ∀ j, p (x j) = x (j + 1) := fun j ↦ (Function.iterate_succ_apply' p j α).symm
  have hSp : (fun z ↦ s(z, p z)) '' S = Emid ∪ {s(α, ε), s(γ, β)} := by
    ext e
    simp only [S, Emid, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, ⟨i, hi, hzi⟩ | hzε, rfl⟩
      · subst z
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · rw [hxm, hpβ', Sym2.eq_swap]; exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨i, hlt, by rw [hpx_step]⟩
      · subst z
        rw [hpε', Sym2.eq_swap]; exact Or.inr (Or.inl rfl)
    · rintro (⟨j, hj, rfl⟩ | rfl | rfl)
      · exact ⟨x j, Or.inl ⟨j, by omega, rfl⟩, by rw [hpx_step]⟩
      · exact ⟨ε, Or.inr rfl, by rw [hpε', Sym2.eq_swap]⟩
      · exact ⟨x m, Or.inl ⟨m, le_rfl, rfl⟩, by rw [hxm, hpβ', Sym2.eq_swap]⟩
  have hSq : (fun z ↦ s(z, q z)) '' S = Emid ∪ {s(α, γ), s(ε, β)} := by
    ext e
    simp only [S, Emid, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, ⟨i, hi, hzi⟩ | hzε, rfl⟩
      · subst z
        rcases i with _ | j
        · rw [hx0, hq_α]; exact Or.inr (Or.inl rfl)
        · have hj : j < m := by omega
          exact Or.inl ⟨j, hj, by rw [hq_step j hj, Sym2.eq_swap]⟩
      · subst z
        rw [hq_ε]; exact Or.inr (Or.inr rfl)
    · rintro (⟨j, hj, rfl⟩ | rfl | rfl)
      · exact ⟨x (j + 1), Or.inl ⟨j + 1, by omega, rfl⟩, by rw [hq_step j hj, Sym2.eq_swap]⟩
      · exact ⟨x 0, Or.inl ⟨0, Nat.zero_le m, rfl⟩, by rw [hx0, hq_α]⟩
      · exact ⟨ε, Or.inr rfl, by rw [hq_ε]⟩
  have hbp := bijOn_sym2_graphOfParentMap (hT.rootParent_self r)
    (fun v ↦ ⟨T.dist v r, hT.iterate_rootParent_dist r v⟩)
  have hdisj : Disjoint Emid {s(α, ε), s(γ, β)} := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, hj, rfl⟩ (he1 | he2)
    · have he1' : s(x j, p (x j)) = s(ε, p ε) := by
        rw [hpx_step, he1, hpε', Sym2.eq_swap]
      exact hx_ne_ε j (by omega) (hbp.injOn (hx_ne_r j (by omega)) hεr he1')
    · rw [Set.mem_singleton_iff] at he2
      have he2' : s(x j, p (x j)) = s(x m, p (x m)) := by
        rw [hpx_step, he2, hxm, hpβ', Sym2.eq_swap]
      have hjm :=
        hx_inj (by omega) le_rfl (hbp.injOn (hx_ne_r j (by omega)) (hx_ne_r m le_rfl) he2')
      omega
  have heq : graphOfParentMap q = T.edgeSwitch α ε γ β := by
    rw [← hT.graphOfParentMap_rootParent_eq r]
    exact graphOfParentMap_eq_edgeSwitch (hT.rootParent_self r)
      (fun v ↦ ⟨T.dist v r, hT.iterate_rootParent_dist r v⟩)
      hq0 hq_reach hαγ_ne hεβ_ne hrS hqp hSp hdisj hSq
  exact heq ▸ isTree_graphOfParentMap hq0 hq_reach

end RootedTreeRewiring

/-! ### 4. Concrete Six-Vertex Witnesses and Sharpness -/

section Witnesses

private lemma rootParent_of_graphOfParentMap {V : Type*} {r : V} {p : V → V}
    (hp0 : p r = r) (hp : ∀ v : V, ∃ k, p^[k] v = r) :
    (isTree_graphOfParentMap hp0 hp).rootParent r = p := by
  let P : {f : V → V // f r = r ∧ ∀ v, ∃ k, f^[k] v = r} := ⟨p, hp0, hp⟩
  let Tsub : {T : SimpleGraph V // T.IsTree} := ⟨graphOfParentMap p, isTree_graphOfParentMap hp0 hp⟩
  have hsymm : (rootedTreeEquivParentMap r).symm P = Tsub :=
    Subtype.ext (rootedTreeEquivParentMap_symm_apply r P)
  have h := congrArg (fun X ↦ (rootedTreeEquivParentMap r X).1) hsymm
  simpa only [rootedTreeEquivParentMap_apply, Equiv.apply_symm_apply] using h.symm

/-- Parent map `![0, 0, 0, 1, 1, 2]` on `Fin 6` for `SimpleGraph.branchedSixTree`. -/
def branchedSixParent : Fin 6 → Fin 6 := ![0, 0, 0, 1, 1, 2]

/-- Branched six-vertex tree on `Fin 6` induced by `SimpleGraph.branchedSixParent` rooted at `0`. -/
def branchedSixTree : SimpleGraph (Fin 6) :=
  graphOfParentMap branchedSixParent

/-- Computable decidability of adjacency in `SimpleGraph.branchedSixTree`. -/
instance instDecidableRelBranchedSixTree : DecidableRel branchedSixTree.Adj :=
  fun u v ↦ decidable_of_iff' _ (graphOfParentMap_adj branchedSixParent u v)

private lemma branchedSixParent_zero : branchedSixParent 0 = 0 := rfl

private lemma branchedSixParent_iter (v : Fin 6) : ∃ k, branchedSixParent^[k] v = 0 :=
  ⟨2, by fin_cases v <;> decide⟩

/-- `SimpleGraph.branchedSixTree` is a tree on `Fin 6`. -/
theorem isTree_branchedSixTree : branchedSixTree.IsTree :=
  isTree_graphOfParentMap branchedSixParent_zero branchedSixParent_iter

private lemma rootParent_branchedSixTree :
    isTree_branchedSixTree.rootParent 0 = branchedSixParent :=
  rootParent_of_graphOfParentMap branchedSixParent_zero branchedSixParent_iter

/-- Positive six-vertex witness: on `branchedSixTree` rooted at `0`, switching `{3, 1}` and
`{0, 2}` to `{3, 0}` and `{1, 2}` preserves `IsTree` and all vertex degrees while shifting the
second Zagreb sum `∑ d_a * d_b` by `-1`. -/
theorem branchedSixTree_edgeSwitch_witness :
    let hT := isTree_branchedSixTree
    branchedSixTree.dist 0 2 < branchedSixTree.dist 0 3 ∧
      hT.IsChild 0 0 2 ∧
      hT.IsChild 0 1 3 ∧
      ¬ hT.IsAncestor 0 2 3 ∧
      (branchedSixTree.edgeSwitch 3 1 0 2).IsTree ∧
      (∀ x : Fin 6, (branchedSixTree.edgeSwitch 3 1 0 2).degree x = branchedSixTree.degree x) ∧
      branchedSixTree.edgeDegreeSum (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _) -
        (branchedSixTree.edgeSwitch 3 1 0 2).edgeDegreeSum
          (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _) = -1 := by
  intro hT
  have hc2 : hT.IsChild 0 0 2 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_branchedSixTree]; decide
  have hc1 : hT.IsChild 0 0 1 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_branchedSixTree]; decide
  have hc3 : hT.IsChild 0 1 3 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_branchedSixTree]; decide
  have hd2 : branchedSixTree.dist 0 2 = 1 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc2).2; rw [dist_self] at this; exact this
  have hd1 : branchedSixTree.dist 0 1 = 1 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc1).2; rw [dist_self] at this; exact this
  have hd3 : branchedSixTree.dist 0 3 = 2 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc3).2; rw [hd1] at this; exact this
  have hlt : branchedSixTree.dist 0 2 < branchedSixTree.dist 0 3 := by omega
  have hnanc : ¬ hT.IsAncestor 0 2 3 := by
    intro hanc
    have hdisj := hT.disjoint_sector_of_isChild_ne hc2 hc1 (by decide)
    exact Set.disjoint_left.mp hdisj hanc hc3.isAncestor
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, htree⟩ :=
    hT.edgeSwitch_of_dist_lt_of_not_isAncestor hlt hc2 hc3 hnanc
  refine ⟨hlt, hc2, hc3, hnanc, htree,
    branchedSixTree.degree_edgeSwitch h1 h2 h3 h4 h5 h6 h7 h8, ?_⟩
  rw [branchedSixTree.edgeDegreeSum_sub_edgeDegreeSum_edgeSwitch h1 h2 h3 h4 h5 h6 h7 h8]
  have hdeg0 : branchedSixTree.degree 0 = 2 := by decide
  have hdeg1 : branchedSixTree.degree 1 = 3 := by decide
  have hdeg2 : branchedSixTree.degree 2 = 2 := by decide
  have hdeg3 : branchedSixTree.degree 3 = 1 := by decide
  rw [hdeg0, hdeg1, hdeg2, hdeg3]
  norm_num

/-- Parent map `![0, 0, 1, 2, 3, 4]` on `Fin 6` for `SimpleGraph.pathSixTree`. -/
def pathSixParent : Fin 6 → Fin 6 := ![0, 0, 1, 2, 3, 4]

/-- Six-vertex path `0 — 1 — 2 — 3 — 4 — 5` on `Fin 6` induced by `SimpleGraph.pathSixParent`. -/
def pathSixTree : SimpleGraph (Fin 6) :=
  graphOfParentMap pathSixParent

/-- Computable decidability of adjacency in `SimpleGraph.pathSixTree`. -/
instance instDecidableRelPathSixTree : DecidableRel pathSixTree.Adj :=
  fun u v ↦ decidable_of_iff' _ (graphOfParentMap_adj pathSixParent u v)

private lemma pathSixParent_zero : pathSixParent 0 = 0 := rfl

private lemma pathSixParent_iter (v : Fin 6) : ∃ k, pathSixParent^[k] v = 0 :=
  ⟨5, by fin_cases v <;> decide⟩

/-- `SimpleGraph.pathSixTree` is a tree on `Fin 6`. -/
theorem isTree_pathSixTree : pathSixTree.IsTree :=
  isTree_graphOfParentMap pathSixParent_zero pathSixParent_iter

private lemma rootParent_pathSixTree :
    isTree_pathSixTree.rootParent 0 = pathSixParent :=
  rootParent_of_graphOfParentMap pathSixParent_zero pathSixParent_iter

/-- Sharpness of the `¬ hT.IsAncestor r β α` hypothesis in
`IsTree.edgeSwitch_of_dist_lt_of_not_isAncestor`: on `pathSixTree` rooted at `0` with `γ = 0`,
`β = 1`, `δ = 3`, and `α = 4`, all remaining hypotheses and `β ≠ δ` hold, `β` is an ancestor of
`α`, and `(pathSixTree.edgeSwitch 4 3 0 1)` is disconnected and hence not a tree. -/
theorem not_isTree_pathSixTree_edgeSwitch_of_isAncestor :
    let hT := isTree_pathSixTree
    pathSixTree.dist 0 1 < pathSixTree.dist 0 4 ∧
      hT.IsChild 0 0 1 ∧
      hT.IsChild 0 3 4 ∧
      (1 : Fin 6) ≠ 3 ∧
      hT.IsAncestor 0 1 4 ∧
      ¬ (pathSixTree.edgeSwitch 4 3 0 1).IsTree := by
  intro hT
  have hc1 : hT.IsChild 0 0 1 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_pathSixTree]; decide
  have hc2 : hT.IsChild 0 1 2 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_pathSixTree]; decide
  have hc3 : hT.IsChild 0 2 3 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_pathSixTree]; decide
  have hc4 : hT.IsChild 0 3 4 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_pathSixTree]; decide
  have hd1 : pathSixTree.dist 0 1 = 1 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc1).2; rw [dist_self] at this; exact this
  have hd2 : pathSixTree.dist 0 2 = 2 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc2).2; rw [hd1] at this; exact this
  have hd3 : pathSixTree.dist 0 3 = 3 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc3).2; rw [hd2] at this; exact this
  have hd4 : pathSixTree.dist 0 4 = 4 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc4).2; rw [hd3] at this; exact this
  have hanc : hT.IsAncestor 0 1 4 :=
    hT.isAncestor_trans hc2.isAncestor (hT.isAncestor_trans hc3.isAncestor hc4.isAncestor)
  refine ⟨by omega, hc1, hc4, by decide, hanc, fun htree ↦ ?_⟩
  let C : Fin 6 → Prop := fun v ↦ v = 0 ∨ v = 4 ∨ v = 5
  have hclosed : ∀ a b : Fin 6, (pathSixTree.edgeSwitch 4 3 0 1).Adj a b → C a → C b := by
    intro a b hab ha
    revert hab ha
    fin_cases a <;> fin_cases b <;> decide
  have hwalk : ∀ {a b : Fin 6} (w : (pathSixTree.edgeSwitch 4 3 0 1).Walk a b),
      C a → C b := by
    intro a b w ha
    induction w with
    | nil => exact ha
    | @cons x y z hxy rest ih => exact ih (hclosed x y hxy ha)
  obtain ⟨w⟩ := htree.connected (0 : Fin 6) 1
  have h1mem : C 1 := hwalk w (Or.inl rfl)
  rcases h1mem with h | h | h <;> exact absurd h (by decide)

end Witnesses

end SimpleGraph
