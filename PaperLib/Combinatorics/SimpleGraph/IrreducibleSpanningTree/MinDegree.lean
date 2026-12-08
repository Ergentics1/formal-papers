module

public import PaperLib.Combinatorics.SimpleGraph.IrreducibleSpanningTree.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum-Degree Existence Criterion for Stem-Free Spanning Trees and HISTs

Sharp order-root minimum-degree existence theorems for `[2, k]`-spanning trees (`[2, k]`-STs) and
homeomorphically irreducible spanning trees (HISTs) in finite connected simple graphs:

1. **Small-order emptiness bounds
   (`SimpleGraph.not_four_mul_sqrt_le_minDegree_of_card_le_seventeen`,
   `SimpleGraph.not_stemFreeConst_mul_sqrt_le_minDegree_of_card_le_seventeen`)**:
   no nonempty finite simple graph of order `1 ≤ |V| ≤ 17` satisfies `4√|V| ≤ δ(G)` (or
   `c_k√|V| ≤ δ(G)` for `2 ≤ k`), showing that `|V| = 18` is the minimal non-vacuous order at
   `k = 2`.
2. **Minimum-degree `[2, k]`-spanning tree theorem
   (`SimpleGraph.exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree`)**:
   for every `k ≥ 2`, every finite connected simple graph `G` satisfying `c_k√|V| ≤ δ(G)` with
   `c_k = √(k(k - 1)(k + 2√(2k) + 2))` admits a `[2, k]`-spanning tree, proved via stem-isolated
   partial `[2, k]`-trees, rooted-tree leaf rewiring, stem-deficit potential control, and double
   counting of high- and low-out-degree augmentation rounds.
3. **HIST minimum-degree corollaries and witnesses
   (`SimpleGraph.exists_isHIST_of_four_mul_sqrt_le_minDegree`,
   `SimpleGraph.exists_isHIST_of_four_mul_sqrt_two_mul_le_minDegree`,
   `SimpleGraph.four_mul_sqrt_card_le_minDegree_top_fin_eighteen`,
   `SimpleGraph.exists_isHIST_top_fin_eighteen`)**:
   specializing `k = 2` (`c_2 = 4`) yields a HIST under `4√|V| ≤ δ(G)` (and a fortiori under
   `4√(2|V|) ≤ δ(G)`), witnessed at the minimal order `|V| = 18` by `⊤ : SimpleGraph (Fin 18)`.

## Main declarations

- `SimpleGraph.not_four_mul_sqrt_le_minDegree_of_card_le_seventeen`
- `SimpleGraph.not_stemFreeConst_mul_sqrt_le_minDegree_of_card_le_seventeen`
- `SimpleGraph.exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree`
- `SimpleGraph.exists_isHIST_of_four_mul_sqrt_le_minDegree`
- `SimpleGraph.exists_isHIST_of_four_mul_sqrt_two_mul_le_minDegree`
- `SimpleGraph.four_mul_sqrt_card_le_minDegree_top_fin_eighteen`
- `SimpleGraph.exists_isHIST_top_fin_eighteen`
-/

public section

namespace SimpleGraph

/-! ### 1. Small-Order Emptiness Bounds -/

section SmallOrder

/-- No nonempty finite simple graph of order `1 ≤ |V| ≤ 17` satisfies `4√|V| ≤ δ(G)`, since
`δ(G) ≤ |V| - 1` and `(|V| - 1)² - 16|V| = (|V| - 1)(|V| - 17) - 16 < 0`. -/
theorem not_four_mul_sqrt_le_minDegree_of_card_le_seventeen
    {V : Type*} [Fintype V] [Nonempty V] (hcard : Fintype.card V ≤ 17)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ¬ (4 * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ)) := by
  intro hle
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hlt : G.minDegree < Fintype.card V := G.minDegree_lt_card
  have hdeg : (G.minDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have hm : G.minDegree + 1 ≤ Fintype.card V := hlt
    have hmr : (G.minDegree : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm
    linarith
  have hn_low : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn1
  have hn_high : (Fintype.card V : ℝ) ≤ 17 := by exact_mod_cast hcard
  have hsq_lhs : (4 * Real.sqrt (Fintype.card V)) ^ 2 = 16 * (Fintype.card V : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hnonneg : 0 ≤ 4 * Real.sqrt (Fintype.card V) := by positivity
  have hsq_le : 16 * (Fintype.card V : ℝ) ≤ ((Fintype.card V : ℝ) - 1) ^ 2 := by
    nlinarith [hle, hdeg, hsq_lhs, hnonneg]
  nlinarith

/-- For every `2 ≤ k`, no nonempty finite simple graph of order `1 ≤ |V| ≤ 17` satisfies
`c_k√|V| ≤ δ(G)`. -/
theorem not_stemFreeConst_mul_sqrt_le_minDegree_of_card_le_seventeen
    {V : Type*} [Fintype V] [Nonempty V] {k : ℕ} (hk : 2 ≤ k) (hcard : Fintype.card V ≤ 17)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ¬ (stemFreeConst k * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ)) := by
  intro hle
  refine not_four_mul_sqrt_le_minDegree_of_card_le_seventeen hcard G ?_
  have hc : 4 ≤ stemFreeConst k := four_le_stemFreeConst hk
  have hs : 0 ≤ Real.sqrt (Fintype.card V) := Real.sqrt_nonneg _
  exact (mul_le_mul_of_nonneg_right hc hs).trans hle

end SmallOrder

/-! ### 2. Rooted-Tree Leaf Rewiring on Induced Subgraphs -/

section LeafRewiring

open PaperLib.SimpleGraph

private lemma ncard_neighborSet_eq_one_or_le_of_isStemFreeTree {n k : ℕ} {W : Finset (Fin n)}
    (hW : 2 ≤ W.card) {T : SimpleGraph (W : Set (Fin n))} (hT : T.IsStemFreeTree k)
    (v : (W : Set (Fin n))) :
    (T.neighborSet v).ncard = 1 ∨ k + 1 ≤ (T.neighborSet v).ncard := by
  classical
  have hcard : 2 ≤ Fintype.card (W : Set (Fin n)) := by simpa using hW
  have hv := ((isStemFreeTree_iff_degree_eq_one_or_le hcard).mp hT).2 v
  simpa using hv

private lemma parentTree_treeParent_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (s₀ : V) :
    parentTree s₀ (hT.treeParent s₀) = T := by
  ext u v
  rw [parentTree_adj]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hadj ↦ ⟨T.ne_of_adj hadj, ?_⟩⟩
  · rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact (hT.adj_treeParent hu).symm
    · exact hT.adj_treeParent hv
  · rcases (hT.adj_iff_isChild_or_isChild (o := s₀)).mp hadj with hc | hc
    · exact Or.inr ⟨hc.ne_root, (hT.treeParent_eq_iff hc.ne_root).mpr hc⟩
    · exact Or.inl ⟨hc.ne_root, (hT.treeParent_eq_iff hc.ne_root).mpr hc⟩

private noncomputable def cStar {n : ℕ} {W : Finset (Fin n)} {T : SimpleGraph ↥(W : Set (Fin n))}
    (hT : T.IsTree) (s₀ ℓ v : ↥(W : Set (Fin n))) : Finset ↥(W : Set (Fin n)) :=
  Finset.univ.filter fun u ↦ u ≠ s₀ ∧ hT.treeParent s₀ u = v ∧ u ≠ ℓ

private lemma mem_cStar_iff {n : ℕ} {W : Finset (Fin n)} {T : SimpleGraph ↥(W : Set (Fin n))}
    {hT : T.IsTree} {s₀ ℓ v u : ↥(W : Set (Fin n))} :
    u ∈ cStar hT s₀ ℓ v ↔ u ≠ s₀ ∧ hT.treeParent s₀ u = v ∧ u ≠ ℓ := by
  simp [cStar]

private lemma treeParent_leaf_eq_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {s₀ ℓ : V} (hℓ : T.neighborSet ℓ = {s₀}) :
    hT.treeParent s₀ ℓ = s₀ ∧ ℓ ≠ s₀ ∧ ∀ u ≠ s₀, hT.treeParent s₀ u ≠ ℓ := by
  have hadj : T.Adj ℓ s₀ := by
    have : s₀ ∈ T.neighborSet ℓ := by simp [hℓ]
    exact this
  have hne : ℓ ≠ s₀ := T.ne_of_adj hadj
  have hpar : hT.treeParent s₀ ℓ = s₀ := by
    have : hT.treeParent s₀ ℓ ∈ T.neighborSet ℓ := (hT.adj_treeParent hne).symm
    simpa [hℓ] using this
  refine ⟨hpar, hne, fun u hu hp ↦ hu ?_⟩
  have hadju : T.Adj (hT.treeParent s₀ u) u := hT.adj_treeParent hu
  rw [hp] at hadju
  have : u ∈ T.neighborSet ℓ := hadju
  simpa [hℓ] using this

private lemma ncard_neighborSet_eq_card_cStar_add_one {n : ℕ} {W : Finset (Fin n)}
    {T : SimpleGraph ↥(W : Set (Fin n))} (hT : T.IsTree) {s₀ ℓ : ↥(W : Set (Fin n))}
    (hℓ : T.neighborSet ℓ = {s₀}) (v : ↥(W : Set (Fin n))) :
    (T.neighborSet v).ncard = (cStar hT s₀ ℓ v).card + 1 := by
  obtain ⟨hparℓ, hℓ_ne, _⟩ := treeParent_leaf_eq_root hT hℓ
  have hρ : ∀ w ≠ s₀, T.vertexLength s₀ (hT.treeParent s₀ w) < T.vertexLength s₀ w := fun w hw ↦ by
    have := hT.vertexLength_treeParent_add_one hw
    omega
  have hnc : (T.neighborSet v).ncard =
      ((parentTree s₀ (hT.treeParent s₀)).neighborSet v).ncard := by
    rw [parentTree_treeParent_eq hT s₀]
  rw [hnc]
  by_cases hvs : v = s₀
  · subst hvs
    rw [ncard_neighborSet_parentTree_root]
    have hset : {u : ↥(W : Set (Fin n)) | u ≠ v ∧ hT.treeParent v u = v} =
        insert ℓ (cStar hT v ℓ v : Set ↥(W : Set (Fin n))) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Finset.mem_coe, mem_cStar_iff]
      by_cases huℓ : u = ℓ
      · subst huℓ; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hℓ_ne, hparℓ⟩⟩
      · exact ⟨fun h ↦ Or.inr ⟨h.1, h.2, huℓ⟩,
          fun h ↦ h.elim (fun h ↦ absurd h huℓ) fun h ↦ ⟨h.1, h.2.1⟩⟩
    have hnotMem : ℓ ∉ (cStar hT v ℓ v : Set ↥(W : Set (Fin n))) := by
      simp [cStar]
    rw [hset, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _), Set.ncard_coe_finset,
      Nat.add_comm]
  · rw [ncard_neighborSet_parentTree_of_ne hρ hvs]
    have hset : {u : ↥(W : Set (Fin n)) | u ≠ s₀ ∧ hT.treeParent s₀ u = v} =
        (cStar hT s₀ ℓ v : Set ↥(W : Set (Fin n))) := by
      ext u
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_cStar_iff]
      refine ⟨fun ⟨hu, hp⟩ ↦ ⟨hu, hp, fun huℓ ↦ ?_⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
      rw [huℓ, hparℓ] at hp
      exact hvs hp.symm
    rw [hset, Set.ncard_coe_finset, Nat.add_comm]

private lemma disjoint_cStar {n : ℕ} {W : Finset (Fin n)} {T : SimpleGraph ↥(W : Set (Fin n))}
    (hT : T.IsTree) (s₀ ℓ : ↥(W : Set (Fin n))) {v₁ v₂ : ↥(W : Set (Fin n))} (hne : v₁ ≠ v₂) :
    Disjoint (cStar hT s₀ ℓ v₁) (cStar hT s₀ ℓ v₂) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  rw [mem_cStar_iff] at h1 h2
  exact hne (h1.2.1.symm.trans h2.2.1)

private noncomputable def rewireParent {n : ℕ} {W N_R : Finset (Fin n)}
    {T : SimpleGraph ↥(W : Set (Fin n))} (hT : T.IsTree) (s₀ ℓ : ↥(W : Set (Fin n)))
    (Z : Finset ↥(W : Set (Fin n))) (x : ↥((W ∪ N_R : Finset (Fin n)) : Set (Fin n))) :
    ↥((W ∪ N_R : Finset (Fin n)) : Set (Fin n)) :=
  if hxW : x.1 ∈ W then
    if ⟨x.1, hxW⟩ ∈ Z then ⟨ℓ.1, Finset.mem_union_left _ ℓ.2⟩
    else
      let p := hT.treeParent s₀ ⟨x.1, hxW⟩
      ⟨p.1, Finset.mem_union_left _ p.2⟩
  else ⟨ℓ.1, Finset.mem_union_left _ ℓ.2⟩

private noncomputable def rewireHeight {n : ℕ} {W N_R : Finset (Fin n)}
    (T : SimpleGraph ↥(W : Set (Fin n))) (s₀ ℓ : ↥(W : Set (Fin n)))
    (x : ↥((W ∪ N_R : Finset (Fin n)) : Set (Fin n))) : ℕ :=
  if hxW : x.1 ∈ W then
    if x.1 = s₀.1 then 0
    else if x.1 = ℓ.1 then 1
    else 1 + T.vertexLength s₀ ⟨x.1, hxW⟩
  else 2

private noncomputable def rewireTree {n : ℕ} {W N_R : Finset (Fin n)}
    {T : SimpleGraph ↥(W : Set (Fin n))} (hT : T.IsTree) (s₀ ℓ : ↥(W : Set (Fin n)))
    (Z : Finset ↥(W : Set (Fin n))) :
    SimpleGraph ↥((W ∪ N_R : Finset (Fin n)) : Set (Fin n)) :=
  parentTree ⟨s₀.1, Finset.mem_union_left _ s₀.2⟩ (rewireParent hT s₀ ℓ Z)

private lemma rewireHeight_lt {n : ℕ} {W N_R : Finset (Fin n)}
    {T : SimpleGraph ↥(W : Set (Fin n))} (hT : T.IsTree) {s₀ ℓ : ↥(W : Set (Fin n))}
    (hℓ : T.neighborSet ℓ = {s₀}) {Z : Finset ↥(W : Set (Fin n))}
    (hZ : ∀ u ∈ Z, u ≠ s₀ ∧ u ≠ ℓ) :
    ∀ x ≠ (⟨s₀.1, Finset.mem_union_left _ s₀.2⟩ : ↥((W ∪ N_R : Finset (Fin n)) : Set (Fin n))),
      rewireHeight T s₀ ℓ (rewireParent hT s₀ ℓ Z x) < rewireHeight T s₀ ℓ x := by
  obtain ⟨hparℓ, hℓ_ne, hno_child⟩ := treeParent_leaf_eq_root hT hℓ
  have hℓ_ne_val : ℓ.1 ≠ s₀.1 := fun h ↦ hℓ_ne (Subtype.ext h)
  have hℓ_height : rewireHeight (N_R := N_R) T s₀ ℓ ⟨ℓ.1, Finset.mem_union_left _ ℓ.2⟩ = 1 := by
    simp [rewireHeight, hℓ_ne_val]
  have hs_height : rewireHeight (N_R := N_R) T s₀ ℓ ⟨s₀.1, Finset.mem_union_left _ s₀.2⟩ = 0 := by
    simp [rewireHeight]
  intro x hx
  have hxs_val : x.1 ≠ s₀.1 := fun h ↦ hx (Subtype.ext h)
  by_cases hxW : x.1 ∈ W
  · let u : ↥(W : Set (Fin n)) := ⟨x.1, hxW⟩
    have hus : u ≠ s₀ := fun h ↦ hxs_val (congrArg Subtype.val h)
    by_cases huZ : u ∈ Z
    · obtain ⟨_, huℓ⟩ := hZ u huZ
      have hxℓ_val : x.1 ≠ ℓ.1 := fun h ↦ huℓ (Subtype.ext h)
      have hpos : 0 < T.vertexLength s₀ u := hT.vertexLength_pos_of_ne hus
      have hp_eq : rewireParent (N_R := N_R) hT s₀ ℓ Z x =
          ⟨ℓ.1, Finset.mem_union_left _ ℓ.2⟩ := by simp [rewireParent, hxW, huZ, u]
      have hx_h : rewireHeight T s₀ ℓ x = 1 + T.vertexLength s₀ u := by
        simp [rewireHeight, hxW, hxs_val, hxℓ_val, u]
      rw [hp_eq, hℓ_height, hx_h]; omega
    · by_cases huℓ : u = ℓ
      · have hxℓ_val : x.1 = ℓ.1 := congrArg Subtype.val huℓ
        have hℓnotZ : ℓ ∉ Z := huℓ ▸ huZ
        have hp_eq : rewireParent (N_R := N_R) hT s₀ ℓ Z x =
            ⟨s₀.1, Finset.mem_union_left _ s₀.2⟩ := by
          simp [rewireParent, hxW, u, huℓ, hℓnotZ, hparℓ]
        have hx_h : rewireHeight T s₀ ℓ x = 1 := by
          simp [rewireHeight, hℓ_ne_val, hxℓ_val]
        rw [hp_eq, hs_height, hx_h]; omega
      · have hxℓ_val : x.1 ≠ ℓ.1 := fun h ↦ huℓ (Subtype.ext h)
        let p := hT.treeParent s₀ u
        have hpℓ : p ≠ ℓ := hno_child u hus
        have hpℓ_val : p.1 ≠ ℓ.1 := fun h ↦ hpℓ (Subtype.ext h)
        have hstep : T.vertexLength s₀ p + 1 = T.vertexLength s₀ u :=
          hT.vertexLength_treeParent_add_one hus
        have hp_eq : rewireParent (N_R := N_R) hT s₀ ℓ Z x =
            ⟨p.1, Finset.mem_union_left _ p.2⟩ := by simp [rewireParent, hxW, huZ, u, p]
        have hx_h : rewireHeight T s₀ ℓ x = 1 + T.vertexLength s₀ u := by
          simp [rewireHeight, hxW, hxs_val, hxℓ_val, u]
        rw [hp_eq, hx_h]
        by_cases hps : p.1 = s₀.1
        · have hph : rewireHeight (N_R := N_R) T s₀ ℓ ⟨p.1, Finset.mem_union_left _ p.2⟩ = 0 := by
            simp [rewireHeight, hps]
          rw [hph]; omega
        · have hph : rewireHeight (N_R := N_R) T s₀ ℓ ⟨p.1, Finset.mem_union_left _ p.2⟩ =
              1 + T.vertexLength s₀ p := by
            simp [rewireHeight, hps, hpℓ_val]
          rw [hph]; omega
  · have hp_eq : rewireParent (N_R := N_R) hT s₀ ℓ Z x =
        ⟨ℓ.1, Finset.mem_union_left _ ℓ.2⟩ := by simp [rewireParent, hxW]
    have hx_h : rewireHeight T s₀ ℓ x = 2 := by simp [rewireHeight, hxW]
    rw [hp_eq, hℓ_height, hx_h]; omega

private lemma rewireTree_spec {n : ℕ} {G : SimpleGraph (Fin n)} {W N_R : Finset (Fin n)}
    (hdisj : Disjoint W N_R) {T : SimpleGraph ↥(W : Set (Fin n))}
    (hsub : T ≤ G.induce (W : Set (Fin n))) (hT : T.IsTree) {s₀ ℓ : ↥(W : Set (Fin n))}
    (hNR : ∀ y ∈ N_R, G.Adj ℓ.1 y) (hℓ : T.neighborSet ℓ = {s₀})
    {Z : Finset ↥(W : Set (Fin n))} (hZ : ∀ u ∈ Z, u ≠ s₀ ∧ u ≠ ℓ ∧ G.Adj ℓ.1 u.1) :
    let W' := W ∪ N_R
    let ι : ↥(W : Set (Fin n)) → ↥(W' : Set (Fin n)) := fun u ↦ ⟨u.1, Finset.mem_union_left _ u.2⟩
    let T' := rewireTree (N_R := N_R) hT s₀ ℓ Z
    T' ≤ G.induce (W' : Set (Fin n)) ∧
      T'.IsTree ∧
      (T'.neighborSet (ι ℓ)).ncard = 1 + N_R.card + Z.card ∧
      (∀ v : ↥(W : Set (Fin n)), v ≠ ℓ →
        (T'.neighborSet (ι v)).ncard = (T.neighborSet v).ncard - (cStar hT s₀ ℓ v ∩ Z).card) ∧
      (∀ x : ↥(W' : Set (Fin n)), x.1 ∈ N_R → (T'.neighborSet x).ncard = 1) := by
  intro W' ι T'
  obtain ⟨hparℓ, hℓ_ne, hno_child⟩ := treeParent_leaf_eq_root hT hℓ
  have hZ_ne : ∀ u ∈ Z, u ≠ s₀ ∧ u ≠ ℓ := fun u hu ↦ ⟨(hZ u hu).1, (hZ u hu).2.1⟩
  have hρ := rewireHeight_lt (N_R := N_R) hT hℓ hZ_ne
  have hsub' : T' ≤ G.induce (W' : Set (Fin n)) := by
    refine parentTree_le fun x hx ↦ ?_
    change G.Adj x.1 (rewireParent hT s₀ ℓ Z x).1
    by_cases hxW : x.1 ∈ W
    · by_cases huZ : (⟨x.1, hxW⟩ : ↥(W : Set (Fin n))) ∈ Z
      · simp only [rewireParent, hxW, ↓reduceDIte, huZ, ↓reduceIte]
        exact (hZ ⟨x.1, hxW⟩ huZ).2.2.symm
      · simp only [rewireParent, hxW, ↓reduceDIte, huZ, ↓reduceIte]
        have hus : (⟨x.1, hxW⟩ : ↥(W : Set (Fin n))) ≠ s₀ := fun h ↦
          hx (Subtype.ext (congrArg Subtype.val h : x.1 = s₀.1))
        exact hsub (hT.adj_treeParent hus).symm
    · simp only [rewireParent, hxW, ↓reduceDIte]
      have hxNR : x.1 ∈ N_R := (Finset.mem_union.mp x.2).resolve_left hxW
      exact (hNR x.1 hxNR).symm
  have htree' : T'.IsTree := isTree_parentTree_of_lt hρ
  have hι_inj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hdeg_ℓ : (T'.neighborSet (ι ℓ)).ncard = 1 + N_R.card + Z.card := by
    have hℓ'_ne : ι ℓ ≠ ι s₀ := hι_inj.ne hℓ_ne
    change ((parentTree (ι s₀) (rewireParent hT s₀ ℓ Z)).neighborSet (ι ℓ)).ncard = _
    rw [ncard_neighborSet_parentTree_of_ne hρ hℓ'_ne]
    let ιNR : ↥N_R → ↥(W' : Set (Fin n)) := fun y ↦ ⟨y.1, Finset.mem_union_right _ y.2⟩
    have hιNR_inj : Function.Injective ιNR := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    let Z_fin : Finset ↥(W' : Set (Fin n)) := Z.map ⟨ι, hι_inj⟩
    let NR_fin : Finset ↥(W' : Set (Fin n)) := N_R.attach.map ⟨ιNR, hιNR_inj⟩
    have hdisj_f : Disjoint Z_fin NR_fin := by
      rw [Finset.disjoint_left]
      intro y hyZ hyNR
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hyZ
      obtain ⟨⟨z, hzNR⟩, _, hz_eq⟩ := Finset.mem_map.mp hyNR
      have hzW : z ∈ W := by
        have : z = u.1 := congrArg Subtype.val hz_eq
        exact this ▸ u.2
      exact Finset.disjoint_left.mp hdisj hzW hzNR
    have hset : {y : ↥(W' : Set (Fin n)) | y ≠ ι s₀ ∧ rewireParent hT s₀ ℓ Z y = ι ℓ} =
        ((Z_fin ∪ NR_fin : Finset ↥(W' : Set (Fin n))) : Set ↥(W' : Set (Fin n))) := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe,
        Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_attach, true_and,
        Z_fin, NR_fin, ιNR]
      by_cases hyW : y.1 ∈ W
      · let u : ↥(W : Set (Fin n)) := ⟨y.1, hyW⟩
        have hy_eq : y = ι u := Subtype.ext rfl
        have hnotNR : ¬ ∃ a : ↥N_R, (⟨a.1, Finset.mem_union_right W a.2⟩ :
            ↥(W' : Set (Fin n))) = y := by
          rintro ⟨a, heq⟩
          have ha_eq : a.1 = y.1 := congrArg Subtype.val heq
          exact Finset.disjoint_left.mp hdisj hyW (ha_eq ▸ a.2)
        simp only [hnotNR, or_false]
        by_cases huZ : u ∈ Z
        · have hp : rewireParent hT s₀ ℓ Z y = ι ℓ := by simp [rewireParent, hyW, huZ, u, ι]
          have hys : y ≠ ι s₀ := by
            rw [hy_eq]; exact hι_inj.ne (hZ u huZ).1
          exact ⟨fun _ ↦ ⟨u, huZ, hy_eq.symm⟩, fun _ ↦ ⟨hys, hp⟩⟩
        · refine ⟨fun ⟨hys, hp⟩ ↦ ?_, fun ⟨u', hu'Z, hu'eq⟩ ↦ ?_⟩
          · have hp' : rewireParent hT s₀ ℓ Z y = ι (hT.treeParent s₀ u) := by
              simp [rewireParent, hyW, huZ, u, ι]
            rw [hp'] at hp
            have hus : u ≠ s₀ := fun h ↦ hys (by rw [hy_eq, h])
            exact absurd (hι_inj hp) (hno_child u hus)
          · have : u' = u := hι_inj (hu'eq.trans hy_eq)
            exact absurd (this ▸ hu'Z) huZ
      · have hyNR : y.1 ∈ N_R := (Finset.mem_union.mp y.2).resolve_left hyW
        have hnotZ : ¬ ∃ u ∈ Z, ι u = y := by
          rintro ⟨u, _, heq⟩
          have : y.1 = u.1 := (congrArg Subtype.val heq).symm
          exact hyW (this ▸ u.2)
        have hys : y ≠ ι s₀ := fun h ↦ hyW ((congrArg Subtype.val h).symm ▸ s₀.2)
        have hp : rewireParent hT s₀ ℓ Z y = ι ℓ := by simp [rewireParent, hyW, ι]
        simp only [hnotZ, false_or]
        exact ⟨fun _ ↦ ⟨⟨y.1, hyNR⟩, Subtype.ext rfl⟩, fun _ ↦ ⟨hys, hp⟩⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj_f]
    have hcZ : Z_fin.card = Z.card := Finset.card_map _
    have hcNR : NR_fin.card = N_R.card := by rw [Finset.card_map, Finset.card_attach]
    omega
  have hchild_iff : ∀ {v : ↥(W : Set (Fin n))}, v ≠ ℓ → ∀ y : ↥(W' : Set (Fin n)),
      (y ≠ ι s₀ ∧ rewireParent hT s₀ ℓ Z y = ι v) ↔
        (v = s₀ ∧ y = ι ℓ) ∨ y ∈ ((cStar hT s₀ ℓ v \ Z).map ⟨ι, hι_inj⟩ : Finset _) := by
    intro v hvℓ y
    simp only [Finset.mem_map, Finset.mem_sdiff, mem_cStar_iff, Function.Embedding.coeFn_mk]
    by_cases hyW : y.1 ∈ W
    · let u : ↥(W : Set (Fin n)) := ⟨y.1, hyW⟩
      have hy_eq : y = ι u := Subtype.ext rfl
      by_cases huZ : u ∈ Z
      · have hp : rewireParent hT s₀ ℓ Z y = ι ℓ := by simp [rewireParent, hyW, huZ, u, ι]
        refine ⟨fun ⟨_, hpv⟩ ↦ absurd (hp.symm.trans hpv) (hι_inj.ne hvℓ.symm), ?_⟩
        rintro (⟨_, hyℓ⟩ | ⟨u', ⟨_, hu'notZ⟩, hu'eq⟩)
        · exact False.elim ((hZ u huZ).2.1 (hι_inj (hy_eq.symm.trans hyℓ)))
        · exact False.elim (hu'notZ (hι_inj (hu'eq.trans hy_eq) ▸ huZ))
      · have hp_eq : rewireParent hT s₀ ℓ Z y = ι (hT.treeParent s₀ u) := by
          simp [rewireParent, hyW, huZ, u, ι]
        rw [hp_eq, hy_eq, hι_inj.eq_iff, ne_eq, hι_inj.eq_iff]
        by_cases huℓ : u = ℓ
        · subst huℓ
          rw [hparℓ]
          refine ⟨fun ⟨_, hpv⟩ ↦ Or.inl ⟨hpv.symm, rfl⟩, ?_⟩
          rintro (⟨rfl, _⟩ | ⟨u', ⟨⟨_, _, hu'ℓ⟩, _⟩, hu'eq⟩)
          · exact ⟨hℓ_ne, rfl⟩
          · exact absurd (hι_inj hu'eq) hu'ℓ
        · refine ⟨fun ⟨hus, hpv⟩ ↦ Or.inr ⟨u, ⟨⟨hus, hpv, huℓ⟩, huZ⟩, rfl⟩, ?_⟩
          rintro (⟨_, h2⟩ | ⟨u', ⟨⟨hu's, hu'p, _⟩, _⟩, hu'eq⟩)
          · exact absurd (hι_inj h2) huℓ
          · rcases hι_inj hu'eq with rfl; exact ⟨hu's, hu'p⟩
    · have hp : rewireParent hT s₀ ℓ Z y = ι ℓ := by simp [rewireParent, hyW, ι]
      refine ⟨fun ⟨_, hpv⟩ ↦ absurd (hp.symm.trans hpv) (hι_inj.ne hvℓ.symm), ?_⟩
      rintro (⟨_, rfl⟩ | ⟨u', _, rfl⟩)
      · exact absurd ℓ.2 hyW
      · exact absurd u'.2 hyW
  have hdeg_old : ∀ v : ↥(W : Set (Fin n)), v ≠ ℓ →
      (T'.neighborSet (ι v)).ncard = (T.neighborSet v).ncard - (cStar hT s₀ ℓ v ∩ Z).card := by
    intro v hvℓ
    have hcard_T := ncard_neighborSet_eq_card_cStar_add_one hT hℓ v
    have hle_inter : (cStar hT s₀ ℓ v ∩ Z).card ≤ (cStar hT s₀ ℓ v).card :=
      Finset.card_le_card Finset.inter_subset_left
    let rem : Finset ↥(W' : Set (Fin n)) := (cStar hT s₀ ℓ v \ Z).map ⟨ι, hι_inj⟩
    have hrem_card : rem.card = (cStar hT s₀ ℓ v).card - (cStar hT s₀ ℓ v ∩ Z).card := by
      rw [Finset.card_map, Finset.card_sdiff, Finset.inter_comm]
    change ((parentTree (ι s₀) (rewireParent hT s₀ ℓ Z)).neighborSet (ι v)).ncard = _
    by_cases hvs : v = s₀
    · subst hvs
      rw [ncard_neighborSet_parentTree_root]
      have hset : {y : ↥(W' : Set (Fin n)) | y ≠ ι v ∧ rewireParent hT v ℓ Z y = ι v} =
          insert (ι ℓ) (rem : Set ↥(W' : Set (Fin n))) := by
        ext y; simp [Set.mem_ofPred_eq, hchild_iff hvℓ y, rem]
      have hnotMem : ι ℓ ∉ (rem : Set ↥(W' : Set (Fin n))) := by
        simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_sdiff, mem_cStar_iff,
          Function.Embedding.coeFn_mk, rem]
        rintro ⟨u, ⟨⟨_, _, huℓ⟩, _⟩, heq⟩; exact huℓ (hι_inj heq)
      rw [hset, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _), Set.ncard_coe_finset,
        hrem_card, hcard_T]; omega
    · rw [ncard_neighborSet_parentTree_of_ne hρ (hι_inj.ne hvs)]
      have hset : {y : ↥(W' : Set (Fin n)) | y ≠ ι s₀ ∧ rewireParent hT s₀ ℓ Z y = ι v} =
          (rem : Set ↥(W' : Set (Fin n))) := by
        ext y; simp [Set.mem_ofPred_eq, hchild_iff hvℓ y, hvs, rem]
      rw [hset, Set.ncard_coe_finset, hrem_card, hcard_T]; omega
  have hdeg_new : ∀ x : ↥(W' : Set (Fin n)), x.1 ∈ N_R → (T'.neighborSet x).ncard = 1 := by
    intro x hxNR
    have hxnotW : x.1 ∉ W := Finset.disjoint_right.mp hdisj hxNR
    have hxs : x ≠ ι s₀ := fun h ↦ hxnotW ((congrArg Subtype.val h).symm ▸ s₀.2)
    change ((parentTree (ι s₀) (rewireParent hT s₀ ℓ Z)).neighborSet x).ncard = 1
    rw [ncard_neighborSet_parentTree_of_ne hρ hxs]
    have hemp : {y : ↥(W' : Set (Fin n)) | y ≠ ι s₀ ∧ rewireParent hT s₀ ℓ Z y = x} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hp
      have hpW : (rewireParent hT s₀ ℓ Z y).1 ∈ W := by
        simp only [rewireParent]; split_ifs <;> simp
      exact hxnotW (hp ▸ hpW)
    rw [hemp, Set.ncard_empty]
  exact ⟨hsub', htree', hdeg_ℓ, hdeg_old, hdeg_new⟩

end LeafRewiring

/-! ### 3. Stem-Isolated Partial Trees, Leaf Promotion, and Rewiring Rounds -/

section PartialStates

private def stemDeficit (k d : ℕ) : ℕ :=
  if k + 1 ≤ d then 2 * k - d else 0

private noncomputable def potential (k : ℕ) {n : ℕ} {W : Finset (Fin n)}
    (T : SimpleGraph ↥(W : Set (Fin n))) : ℕ :=
  ∑ s : ↥(W : Set (Fin n)), stemDeficit k (T.neighborSet s).ncard

private lemma potential_eq_sum_old {n k : ℕ} (hk : 1 ≤ k) {W N_R : Finset (Fin n)}
    {T' : SimpleGraph ↥((W ∪ N_R : Finset (Fin n)) : Set (Fin n))}
    (hnew : ∀ x : ↥((W ∪ N_R : Finset (Fin n)) : Set (Fin n)),
      x.1 ∈ N_R → (T'.neighborSet x).ncard = 1) :
    let ι : ↥(W : Set (Fin n)) → ↥((W ∪ N_R : Finset (Fin n)) : Set (Fin n)) :=
      fun u ↦ ⟨u.1, Finset.mem_union_left _ u.2⟩
    potential k T' = ∑ v : ↥(W : Set (Fin n)), stemDeficit k (T'.neighborSet (ι v)).ncard := by
  intro ι
  have hι_inj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  unfold potential
  have hmap : (∑ v : ↥(W : Set (Fin n)), stemDeficit k (T'.neighborSet (ι v)).ncard) =
      ∑ x ∈ Finset.univ.map ⟨ι, hι_inj⟩, stemDeficit k (T'.neighborSet x).ncard := by simp
  rw [hmap]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hxnot ↦ ?_
  have hxnotW : x.1 ∉ W := fun hxW ↦
    hxnot (Finset.mem_map.mpr ⟨⟨x.1, hxW⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
  rw [hnew x ((Finset.mem_union.mp x.2).resolve_left hxnotW)]
  simp only [stemDeficit, ite_eq_right_iff]; omega

private structure ValidState {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) where
  W : Finset (Fin n)
  T : SimpleGraph ↥(W : Set (Fin n))
  hsub : T ≤ G.induce (W : Set (Fin n))
  hsf : T.IsStemFreeTree k
  hcard : 3 ≤ W.card
  hisol : ∀ s : ↥(W : Set (Fin n)), k + 1 ≤ (T.neighborSet s).ncard →
    G.neighborSet s.1 ⊆ (W : Set (Fin n))

private def IsSaturated {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (st : ValidState G k) : Prop :=
  ∀ ℓ : ↥(st.W : Set (Fin n)), (st.T.neighborSet ℓ).ncard = 1 →
    (G.neighborFinset ℓ.1 \ st.W).card ≤ 2 * k - 2

private lemma exists_validState_rewire {n k : ℕ} (hk : 1 ≤ k) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (st : ValidState G k) {s₀ ℓ : ↥(st.W : Set (Fin n))}
    (hℓ : st.T.neighborSet ℓ = {s₀}) {Z : Finset ↥(st.W : Set (Fin n))}
    (hZ : ∀ u ∈ Z, u ≠ s₀ ∧ u ≠ ℓ ∧ G.Adj ℓ.1 u.1)
    (hℓ_deg : k + 1 ≤ 1 + (G.neighborFinset ℓ.1 \ st.W).card + Z.card)
    (hold_deg : ∀ v : ↥(st.W : Set (Fin n)), v ≠ ℓ →
      (st.T.neighborSet v).ncard - (cStar st.hsf.1 s₀ ℓ v ∩ Z).card = 1 ∨
        k + 1 ≤ (st.T.neighborSet v).ncard - (cStar st.hsf.1 s₀ ℓ v ∩ Z).card) :
    ∃ st' : ValidState G k,
      st'.W = st.W ∪ (G.neighborFinset ℓ.1 \ st.W) ∧
      (∀ y : ↥(st'.W : Set (Fin n)),
        y.1 ∈ G.neighborFinset ℓ.1 \ st.W → (st'.T.neighborSet y).ncard = 1) ∧
      potential k st'.T =
        stemDeficit k (1 + (G.neighborFinset ℓ.1 \ st.W).card + Z.card) +
          ∑ v ∈ Finset.univ.erase ℓ,
            stemDeficit k ((st.T.neighborSet v).ncard - (cStar st.hsf.1 s₀ ℓ v ∩ Z).card) := by
  set N_R := G.neighborFinset ℓ.1 \ st.W
  obtain ⟨hsub', htree', hdeg_ℓ, hdeg_old, hdeg_new⟩ :=
    rewireTree_spec (Finset.disjoint_sdiff (s := st.W)) st.hsub st.hsf.1
      (fun y hy ↦ (G.mem_neighborFinset ℓ.1 y).mp (Finset.mem_sdiff.mp hy).1) hℓ hZ
  let T' := rewireTree (N_R := N_R) st.hsf.1 s₀ ℓ Z
  let ι : ↥(st.W : Set (Fin n)) → ↥((st.W ∪ N_R : Finset (Fin n)) : Set (Fin n)) :=
    fun u ↦ ⟨u.1, Finset.mem_union_left _ u.2⟩
  have hdeg_ℓ' : (T'.neighborSet (ι ℓ)).ncard = 1 + N_R.card + Z.card := hdeg_ℓ
  have hdeg_old' : ∀ v : ↥(st.W : Set (Fin n)), v ≠ ℓ →
      (T'.neighborSet (ι v)).ncard =
        (st.T.neighborSet v).ncard - (cStar st.hsf.1 s₀ ℓ v ∩ Z).card := hdeg_old
  have hsf' : T'.IsStemFreeTree k := by
    refine ⟨htree', fun x ⟨h2, hlek⟩ ↦ ?_⟩
    by_cases hxW : x.1 ∈ st.W
    · let v : ↥(st.W : Set (Fin n)) := ⟨x.1, hxW⟩
      have hx_eq : x = ι v := Subtype.ext rfl
      by_cases hvℓ : v = ℓ
      · rw [hx_eq, hvℓ, hdeg_ℓ'] at hlek; omega
      · rw [hx_eq, hdeg_old' v hvℓ] at h2 hlek
        rcases hold_deg v hvℓ with h1 | hk1 <;> omega
    · rw [hdeg_new x ((Finset.mem_union.mp x.2).resolve_left hxW)] at h2; omega
  have hisol' : ∀ x : ↥((st.W ∪ N_R : Finset (Fin n)) : Set (Fin n)),
      k + 1 ≤ (T'.neighborSet x).ncard →
        G.neighborSet x.1 ⊆ ((st.W ∪ N_R : Finset (Fin n)) : Set (Fin n)) := by
    intro x hxk
    by_cases hxW : x.1 ∈ st.W
    · let v : ↥(st.W : Set (Fin n)) := ⟨x.1, hxW⟩
      have hx_eq : x = ι v := Subtype.ext rfl
      by_cases hvℓ : v = ℓ
      · intro y hy
        have hy_mem : y ∈ G.neighborFinset ℓ.1 := (G.mem_neighborFinset ℓ.1 y).mpr (hvℓ ▸ hy)
        rw [Finset.mem_coe]
        by_cases hyW : y ∈ st.W
        · exact Finset.mem_union_left _ hyW
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy_mem, hyW⟩)
      · rw [hx_eq, hdeg_old' v hvℓ] at hxk
        exact (st.hisol v (by omega)).trans (Finset.coe_subset.mpr Finset.subset_union_left)
    · rw [hdeg_new x ((Finset.mem_union.mp x.2).resolve_left hxW)] at hxk; omega
  let st' : ValidState G k :=
    ⟨st.W ∪ N_R, T', hsub', hsf',
      st.hcard.trans (Finset.card_le_card Finset.subset_union_left), hisol'⟩
  refine ⟨st', rfl, hdeg_new, ?_⟩
  change potential k T' = _
  rw [potential_eq_sum_old hk hdeg_new, ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ), hdeg_ℓ']
  congr 1
  exact Finset.sum_congr rfl fun v hv ↦ by rw [hdeg_old' v (Finset.mem_erase.mp hv).1]

private lemma phase1Step {n k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (st : ValidState G k) {ℓ : ↥(st.W : Set (Fin n))} (hℓ1 : (st.T.neighborSet ℓ).ncard = 1)
    (hNR_ge : 2 * k - 1 ≤ (G.neighborFinset ℓ.1 \ st.W).card) :
    ∃ st' : ValidState G k,
      st'.W = st.W ∪ (G.neighborFinset ℓ.1 \ st.W) ∧
      st'.W.card = st.W.card + (G.neighborFinset ℓ.1 \ st.W).card ∧
      potential k st'.T = potential k st.T := by
  have hW3 := st.hcard
  obtain ⟨s₀, hℓ⟩ := Set.ncard_eq_one.mp hℓ1
  obtain ⟨st', hW', _, hpot'⟩ := exists_validState_rewire (by omega) st hℓ (Z := ∅) (by simp)
    (by simp only [Finset.card_empty]; omega) fun v _ ↦ by
      simp only [Finset.inter_empty, Finset.card_empty, Nat.sub_zero]
      exact ncard_neighborSet_eq_one_or_le_of_isStemFreeTree (by omega) st.hsf v
  refine ⟨st', hW', hW' ▸ Finset.card_union_of_disjoint Finset.disjoint_sdiff, ?_⟩
  rw [hpot']; unfold potential
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ), hℓ1]
  simp only [Finset.card_empty, Finset.inter_empty, Nat.add_zero, Nat.sub_zero]
  have h1 : stemDeficit k (1 + (G.neighborFinset ℓ.1 \ st.W).card) = 0 := by
    simp only [stemDeficit]; split_ifs <;> omega
  have h2 : stemDeficit k 1 = 0 := by simp only [stemDeficit]; split_ifs <;> omega
  rw [h1, h2]

private lemma saturatePhase1_aux {n k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] :
    ∀ m : ℕ, ∀ st : ValidState G k, n - st.W.card ≤ m →
      ∃ st' : ValidState G k,
        st.W ⊆ st'.W ∧ IsSaturated st' ∧ potential k st'.T = potential k st.T
  | m, st, hm => by
    by_cases hex : ∃ ℓ : ↥(st.W : Set (Fin n)),
        (st.T.neighborSet ℓ).ncard = 1 ∧ 2 * k - 1 ≤ (G.neighborFinset ℓ.1 \ st.W).card
    · obtain ⟨ℓ, hℓ1, hNR⟩ := hex
      obtain ⟨st₁, hW₁, hcard₁, hpot₁⟩ := phase1Step hk st hℓ1 hNR
      have hcard_le_n : st₁.W.card ≤ n := by
        simpa using Finset.card_le_univ st₁.W
      have hm0 : 1 ≤ m := by omega
      obtain ⟨st', hsub', hsat', hpot'⟩ :=
        saturatePhase1_aux hk (m - 1) st₁ (by omega)
      exact ⟨st', (hW₁ ▸ Finset.subset_union_left).trans hsub', hsat', hpot'.trans hpot₁⟩
    · refine ⟨st, Finset.Subset.refl _, fun ℓ hℓ1 ↦ ?_, rfl⟩
      by_contra hgt
      exact hex ⟨ℓ, hℓ1, by omega⟩

private lemma saturatePhase1 {n k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (st : ValidState G k) :
    ∃ st' : ValidState G k,
      st.W ⊆ st'.W ∧ IsSaturated st' ∧ potential k st'.T = potential k st.T :=
  saturatePhase1_aux hk (n - st.W.card) st le_rfl

private lemma initState_exists {n k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hn : 1 ≤ n) (hδ : 17 ≤ G.minDegree) (h2k : 2 * k ≤ G.minDegree) :
    ∃ r₀ : Fin n, ∃ st : ValidState G k,
      IsSaturated st ∧ G.minDegree + 1 ≤ st.W.card ∧ r₀ ∈ st.W ∧
        G.neighborFinset r₀ ⊆ st.W ∧ potential k st.T = 0 := by
  let r₀ : Fin n := ⟨0, hn⟩
  let W₀ : Finset (Fin n) := insert r₀ (G.neighborFinset r₀)
  have hr₀_notMem : r₀ ∉ G.neighborFinset r₀ := G.notMem_neighborFinset_self r₀
  have hdeg_ge : G.minDegree ≤ G.degree r₀ := G.minDegree_le_degree r₀
  have hW₀_card : W₀.card = 1 + G.degree r₀ := by
    rw [Finset.card_insert_of_notMem hr₀_notMem, G.card_neighborFinset_eq_degree, Nat.add_comm]
  let c₀ : ↥(W₀ : Set (Fin n)) := ⟨r₀, Finset.mem_insert_self _ _⟩
  let T₀ : SimpleGraph ↥(W₀ : Set (Fin n)) := starGraph c₀
  have hsub₀ : T₀ ≤ G.induce (W₀ : Set (Fin n)) := by
    intro u v ⟨hne, h⟩
    change G.Adj u.1 v.1
    rcases h with rfl | rfl
    · have hv_mem : v.1 ∈ insert r₀ (G.neighborFinset r₀) := v.2
      have hv_ne : v.1 ≠ r₀ := fun h ↦ hne (Subtype.ext h.symm)
      exact (G.mem_neighborFinset r₀ v.1).mp ((Finset.mem_insert.mp hv_mem).resolve_left hv_ne)
    · have hu_mem : u.1 ∈ insert r₀ (G.neighborFinset r₀) := u.2
      have hu_ne : u.1 ≠ r₀ := fun h ↦ hne (Subtype.ext h)
      exact ((G.mem_neighborFinset r₀ u.1).mp
        ((Finset.mem_insert.mp hu_mem).resolve_left hu_ne)).symm
  have hsf₀ : T₀.IsStemFreeTree k := by
    refine isStemFreeTree_starGraph c₀ (Or.inr ?_)
    have : Fintype.card ↥(W₀ : Set (Fin n)) = W₀.card := by simp
    omega
  have hnc_center : (T₀.neighborSet c₀).ncard = G.degree r₀ := by
    classical
    have h1 : (T₀.neighborSet c₀).ncard = T₀.degree c₀ := by simp
    rw [h1, degree_starGraph_center]
    have : Fintype.card ↥(W₀ : Set (Fin n)) = W₀.card := by simp
    omega
  have hnc_leaf : ∀ s : ↥(W₀ : Set (Fin n)), s ≠ c₀ → (T₀.neighborSet s).ncard = 1 := by
    intro s hs
    classical
    have h1 : (T₀.neighborSet s).ncard = T₀.degree s := by simp
    rw [h1, degree_starGraph_of_ne_center hs]
  have hisol₀ : ∀ s : ↥(W₀ : Set (Fin n)), k + 1 ≤ (T₀.neighborSet s).ncard →
      G.neighborSet s.1 ⊆ (W₀ : Set (Fin n)) := by
    intro s hsk
    by_cases hsc : s = c₀
    · subst hsc
      intro y hy
      change y ∈ W₀
      exact Finset.mem_insert_of_mem ((G.mem_neighborFinset r₀ y).mpr hy)
    · rw [hnc_leaf s hsc] at hsk; omega
  let st₀ : ValidState G k := ⟨W₀, T₀, hsub₀, hsf₀, by omega, hisol₀⟩
  have hpot₀ : potential k st₀.T = 0 := by
    unfold potential
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsc : s = c₀
    · subst hsc
      change stemDeficit k (T₀.neighborSet c₀).ncard = 0
      rw [hnc_center]; simp only [stemDeficit]; split_ifs <;> omega
    · change stemDeficit k (T₀.neighborSet s).ncard = 0
      rw [hnc_leaf s hsc]; simp only [stemDeficit]; split_ifs <;> omega
  obtain ⟨st, hsub, hsat, hpot⟩ := saturatePhase1 hk st₀
  refine ⟨r₀, st, hsat, ?_, hsub (Finset.mem_insert_self _ _),
    (Finset.subset_insert r₀ _).trans hsub, hpot.trans hpot₀⟩
  have hle : W₀.card ≤ st.W.card := Finset.card_le_card hsub
  omega

private lemma exists_subset_family_sum_eq {α β : Type*} :
    ∀ (S : Finset α) (A : α → Finset β) (b : α → ℕ) (q : ℕ),
      q ≤ ∑ s ∈ S, min (A s).card (b s) →
      ∃ Zf : α → Finset β,
        (∀ s ∈ S, Zf s ⊆ A s ∧ (Zf s).card ≤ b s) ∧ ∑ s ∈ S, (Zf s).card = q := by
  classical
  intro S
  refine Finset.induction_on S ?_ ?_
  · intro A b q hq
    simp only [Finset.sum_empty, nonpos_iff_eq_zero] at hq
    exact ⟨fun _ ↦ ∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [hq]⟩
  · intro a S' ha ih A b q hq
    rw [Finset.sum_insert ha] at hq
    let m := min q (min (A a).card (b a))
    have hmA : m ≤ (A a).card := le_trans (min_le_right _ _) (min_le_left _ _)
    have hmb : m ≤ b a := le_trans (min_le_right _ _) (min_le_right _ _)
    obtain ⟨Za, hZa_sub, hZa_card⟩ := Finset.exists_subset_card_eq hmA
    obtain ⟨Zf', hZf'_mem, hZf'_sum⟩ := ih A b (q - m) (by omega)
    refine ⟨fun s ↦ if s = a then Za else Zf' s, fun s hs ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hs with rfl | hs'
      · simp [hZa_sub, hZa_card, hmb]
      · have hsa : s ≠ a := fun h ↦ ha (h ▸ hs')
        simp [hsa, hZf'_mem s hs']
    · rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hsum_eq : ∑ x ∈ S', (if x = a then Za else Zf' x).card = ∑ x ∈ S', (Zf' x).card :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
          simp [hxa]
      rw [hsum_eq, hZf'_sum, hZa_card]
      omega

private lemma walk_exists_boundary_edge {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} :
    ∀ {a b : Fin n}, a ∈ W → b ∉ W → G.Walk a b → ∃ u ∈ W, ∃ x ∉ W, G.Adj u x
  | _, _, ha, hb, .nil => absurd ha hb
  | a, _, ha, hb, .cons (v := c) hadj rest => by
    by_cases hc : c ∈ W
    · exact walk_exists_boundary_edge hc hb rest
    · exact ⟨a, ha, c, hc, hadj⟩

private lemma exists_leaf_adj_outside {n k : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (st : ValidState G k) (hne : st.W ≠ Finset.univ) :
    ∃ ℓ : ↥(st.W : Set (Fin n)), (st.T.neighborSet ℓ).ncard = 1 ∧
      ∃ x : Fin n, x ∉ st.W ∧ G.Adj ℓ.1 x := by
  have hW3 := st.hcard
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < st.W.card)
  have hex_out : ∃ b : Fin n, b ∉ st.W := by
    by_contra hall
    exact hne (Finset.eq_univ_of_forall fun b ↦ by_contra fun hb ↦ hall ⟨b, hb⟩)
  obtain ⟨b, hb⟩ := hex_out
  obtain ⟨p⟩ := hconn a b
  obtain ⟨u, huW, x, hxnotW, hadj⟩ := walk_exists_boundary_edge ha hb p
  let ℓ : ↥(st.W : Set (Fin n)) := ⟨u, huW⟩
  rcases ncard_neighborSet_eq_one_or_le_of_isStemFreeTree (by omega) st.hsf ℓ with h1 | hk1
  · exact ⟨ℓ, h1, x, hxnotW, hadj⟩
  · exfalso
    exact hxnotW (st.hisol ℓ hk1 hadj)

private structure StepEdge {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (D_R : ℕ) (st st' : ValidState G k) where
  x : Fin n
  hx_notMem : x ∉ st.W
  hx_mem : x ∈ st'.W
  hsub : st.W ⊆ st'.W
  hpot : potential k st'.T ≤ potential k st.T + 2 * (k - 1)
  htype1 : D_R ≤ (G.neighborFinset x \ st.W).card → st.W.card + D_R + 1 ≤ st'.W.card

private lemma finishRound {n k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D_R : ℕ} (hDR : 4 * k - 4 ≤ D_R) (st st_mid : ValidState G k)
    {ℓ : ↥(st.W : Set (Fin n))} {x : Fin n}
    (hx_NR : x ∈ G.neighborFinset ℓ.1 \ st.W)
    (hr_le : (G.neighborFinset ℓ.1 \ st.W).card ≤ 2 * k - 2)
    (hW_mid : st_mid.W = st.W ∪ (G.neighborFinset ℓ.1 \ st.W))
    (hx_leaf : ∀ y : ↥(st_mid.W : Set (Fin n)),
      y.1 ∈ G.neighborFinset ℓ.1 \ st.W → (st_mid.T.neighborSet y).ncard = 1)
    (hpot_mid : potential k st_mid.T ≤ potential k st.T + 2 * (k - 1)) :
    ∃ st' : ValidState G k, IsSaturated st' ∧ Nonempty (StepEdge D_R st st') := by
  have hx_notW : x ∉ st.W := (Finset.mem_sdiff.mp hx_NR).2
  have hx_mem_mid : x ∈ st_mid.W := hW_mid ▸ Finset.mem_union_right _ hx_NR
  have hcard_mid : st_mid.W.card = st.W.card + (G.neighborFinset ℓ.1 \ st.W).card := by
    rw [hW_mid, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  let x_v : ↥(st_mid.W : Set (Fin n)) := ⟨x, hx_mem_mid⟩
  have hx_v_leaf : (st_mid.T.neighborSet x_v).ncard = 1 := hx_leaf x_v hx_NR
  have hsdiff_bound :
      (G.neighborFinset x \ st.W).card ≤
        (G.neighborFinset x \ st_mid.W).card + ((G.neighborFinset ℓ.1 \ st.W).erase x).card := by
    have hsub_u : G.neighborFinset x \ st.W ⊆
        (G.neighborFinset x \ st_mid.W) ∪ ((G.neighborFinset ℓ.1 \ st.W).erase x) := by
      intro z hz
      obtain ⟨hz_adj, hz_notW⟩ := Finset.mem_sdiff.mp hz
      by_cases hz_mid : z ∈ st_mid.W
      · rw [hW_mid] at hz_mid
        have hz_NR : z ∈ G.neighborFinset ℓ.1 \ st.W :=
          (Finset.mem_union.mp hz_mid).resolve_left hz_notW
        have hzx : z ≠ x := fun h ↦ G.notMem_neighborFinset_self x (h ▸ hz_adj)
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzx, hz_NR⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz_adj, hz_mid⟩)
    exact (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
  have herase_card : ((G.neighborFinset ℓ.1 \ st.W).erase x).card =
      (G.neighborFinset ℓ.1 \ st.W).card - 1 := Finset.card_erase_of_mem hx_NR
  have hr_pos : 1 ≤ (G.neighborFinset ℓ.1 \ st.W).card := Finset.card_pos.mpr ⟨x, hx_NR⟩
  by_cases hprom : 2 * k - 1 ≤ (G.neighborFinset x \ st_mid.W).card
  · obtain ⟨st₂, hW₂, hcard₂, hpot₂⟩ := phase1Step hk st_mid hx_v_leaf hprom
    change st₂.W.card = st_mid.W.card + (G.neighborFinset x \ st_mid.W).card at hcard₂
    obtain ⟨st', hsub', hsat', hpot'⟩ := saturatePhase1 hk st₂
    have hsub_all : st.W ⊆ st'.W :=
      (hW_mid ▸ Finset.subset_union_left).trans ((hW₂ ▸ Finset.subset_union_left).trans hsub')
    have hx_mem' : x ∈ st'.W := hsub' (hW₂ ▸ Finset.mem_union_left _ hx_mem_mid)
    refine ⟨st', hsat', ⟨⟨x, hx_notW, hx_mem', hsub_all, ?_, fun hDR_le ↦ ?_⟩⟩⟩
    · rw [hpot', hpot₂]; exact hpot_mid
    · have hle_card : st₂.W.card ≤ st'.W.card := Finset.card_le_card hsub'; omega
  · obtain ⟨st', hsub', hsat', hpot'⟩ := saturatePhase1 hk st_mid
    have hsub_all : st.W ⊆ st'.W := (hW_mid ▸ Finset.subset_union_left).trans hsub'
    refine ⟨st', hsat', ⟨⟨x, hx_notW, hsub' hx_mem_mid, hsub_all, ?_, fun hDR_le ↦ ?_⟩⟩⟩
    · rw [hpot']; exact hpot_mid
    · exfalso; omega

private lemma stepOrStuck {n k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {D_R : ℕ} (hDR : 4 * k - 4 ≤ D_R)
    (st : ValidState G k) (hsat : IsSaturated st) (hne : st.W ≠ Finset.univ) :
    (∃ st' : ValidState G k, IsSaturated st' ∧ Nonempty (StepEdge D_R st st')) ∨
      (∃ x_last : Fin n, x_last ∉ st.W ∧ G.minDegree ≤ 2 * (k - 1) + potential k st.T) := by
  have hW3 := st.hcard
  obtain ⟨ℓ, hℓ1, x, hx_notW, hadj_x⟩ := exists_leaf_adj_outside hconn st hne
  obtain ⟨s₀, hℓ⟩ := Set.ncard_eq_one.mp hℓ1
  set N_R := G.neighborFinset ℓ.1 \ st.W
  set r := N_R.card
  have hr_def : (G.neighborFinset ℓ.1 \ st.W).card = r := rfl
  have hx_NR : x ∈ N_R := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset ℓ.1 x).mpr hadj_x, hx_notW⟩
  have hr_pos : 1 ≤ r := Finset.card_pos.mpr ⟨x, hx_NR⟩
  have hr_le : r ≤ 2 * k - 2 := hsat ℓ hℓ1
  let S : Finset ↥(st.W : Set (Fin n)) :=
    Finset.univ.filter fun s ↦ k + 1 ≤ (st.T.neighborSet s).ncard
  let A : ↥(st.W : Set (Fin n)) → Finset ↥(st.W : Set (Fin n)) :=
    fun s ↦ (cStar st.hsf.1 s₀ ℓ s).filter fun u ↦ G.Adj ℓ.1 u.1
  by_cases hMoveA : ∃ s ∈ S, cStar st.hsf.1 s₀ ℓ s ⊆ A s
  · -- Move A
    obtain ⟨s, hsS, hsA⟩ := hMoveA
    have hs_deg : k + 1 ≤ (st.T.neighborSet s).ncard := (Finset.mem_filter.mp hsS).2
    have hs_ne_ℓ : s ≠ ℓ := fun h ↦ by rw [h, hℓ1] at hs_deg; omega
    set Z := cStar st.hsf.1 s₀ ℓ s
    have hZ_card : (st.T.neighborSet s).ncard = Z.card + 1 :=
      ncard_neighborSet_eq_card_cStar_add_one st.hsf.1 hℓ s
    have hZ : ∀ u ∈ Z, u ≠ s₀ ∧ u ≠ ℓ ∧ G.Adj ℓ.1 u.1 := fun u hu ↦ by
      obtain ⟨huC, hadj⟩ := Finset.mem_filter.mp (hsA hu)
      obtain ⟨hus, _, huℓ⟩ := mem_cStar_iff.mp huC; exact ⟨hus, huℓ, hadj⟩
    have hold_deg : ∀ v : ↥(st.W : Set (Fin n)), v ≠ ℓ →
        (st.T.neighborSet v).ncard - (cStar st.hsf.1 s₀ ℓ v ∩ Z).card = 1 ∨
          k + 1 ≤ (st.T.neighborSet v).ncard - (cStar st.hsf.1 s₀ ℓ v ∩ Z).card := fun v _ ↦ by
      by_cases hvs : v = s
      · subst hvs
        rw [show cStar st.hsf.1 s₀ ℓ v ∩ Z = Z from Finset.inter_self _, hZ_card]; left; omega
      · rw [Finset.disjoint_iff_inter_eq_empty.mp (disjoint_cStar st.hsf.1 s₀ ℓ hvs),
          Finset.card_empty, Nat.sub_zero]
        exact ncard_neighborSet_eq_one_or_le_of_isStemFreeTree (by omega) st.hsf v
    obtain ⟨st_mid, hW_mid, hdeg_new, hpot_mid⟩ :=
      exists_validState_rewire (by omega) st hℓ hZ (by rw [hr_def]; omega) hold_deg
    have hpot_le : potential k st_mid.T ≤ potential k st.T := by
      rw [hpot_mid, hr_def]
      unfold potential
      have hs_er : s ∈ (Finset.univ : Finset ↥(st.W : Set (Fin n))).erase ℓ :=
        Finset.mem_erase.mpr ⟨hs_ne_ℓ, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hs_er,
        ← Finset.add_sum_erase (a := ℓ) _ _ (Finset.mem_univ ℓ),
        ← Finset.add_sum_erase (a := s) _ _ hs_er]
      have hrest : ∑ v ∈ (Finset.univ.erase ℓ).erase s,
            stemDeficit k ((st.T.neighborSet v).ncard - (cStar st.hsf.1 s₀ ℓ v ∩ Z).card) =
          ∑ v ∈ (Finset.univ.erase ℓ).erase s, stemDeficit k (st.T.neighborSet v).ncard :=
        Finset.sum_congr rfl fun v hv ↦ by
          rw [Finset.disjoint_iff_inter_eq_empty.mp
            (disjoint_cStar st.hsf.1 s₀ ℓ (Finset.mem_erase.mp hv).1),
            Finset.card_empty, Nat.sub_zero]
      rw [hrest, show cStar st.hsf.1 s₀ ℓ s ∩ Z = Z from Finset.inter_self _, hℓ1,
        show (st.T.neighborSet s).ncard - Z.card = 1 by omega,
        show 1 + r + Z.card = (st.T.neighborSet s).ncard + r by omega]
      simp only [stemDeficit]; split_ifs <;> omega
    exact Or.inl (finishRound hk hDR st st_mid hx_NR hr_le hW_mid hdeg_new (by omega))
  · by_cases hMoveB : k - r ≤ ∑ s ∈ S, min (A s).card ((st.T.neighborSet s).ncard - (k + 1))
    · -- Move B
      obtain ⟨Zf, hZf_mem, hZf_sum⟩ :=
        exists_subset_family_sum_eq S A (fun s ↦ (st.T.neighborSet s).ncard - (k + 1)) (k - r)
          hMoveB
      set Z := S.biUnion Zf
      have hZf_cStar : ∀ s ∈ S, Zf s ⊆ cStar st.hsf.1 s₀ ℓ s := fun s hs ↦
        (hZf_mem s hs).1.trans (Finset.filter_subset _ _)
      have hdisj_Zf : (S : Set ↥(st.W : Set (Fin n))).PairwiseDisjoint Zf :=
        fun s₁ hs₁ s₂ hs₂ hne ↦
          (disjoint_cStar st.hsf.1 s₀ ℓ hne).mono (hZf_cStar s₁ hs₁) (hZf_cStar s₂ hs₂)
      have hZ_card : Z.card = k - r := by rw [Finset.card_biUnion hdisj_Zf, hZf_sum]
      have hinter_S : ∀ s ∈ S, cStar st.hsf.1 s₀ ℓ s ∩ Z = Zf s := fun s hs ↦ by
        ext u; simp only [Finset.mem_inter, Finset.mem_biUnion, Z]
        refine ⟨fun ⟨huC, s', hs', huZ'⟩ ↦ ?_, fun huZ ↦ ⟨hZf_cStar s hs huZ, s, hs, huZ⟩⟩
        by_cases hss' : s' = s
        · exact hss' ▸ huZ'
        · exact absurd (hZf_cStar s' hs' huZ')
            (Finset.disjoint_left.mp (disjoint_cStar st.hsf.1 s₀ ℓ (Ne.symm hss')) huC)
      have hinter_notS : ∀ v : ↥(st.W : Set (Fin n)), v ∉ S → cStar st.hsf.1 s₀ ℓ v ∩ Z = ∅ := by
        intro v hv
        have hv1 : (st.T.neighborSet v).ncard = 1 := by
          rcases ncard_neighborSet_eq_one_or_le_of_isStemFreeTree (by omega) st.hsf v with h1 | hk1
          · exact h1
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hk1⟩) hv
        have hc0 := ncard_neighborSet_eq_card_cStar_add_one st.hsf.1 hℓ v
        simp [Finset.card_eq_zero.mp (by omega : (cStar st.hsf.1 s₀ ℓ v).card = 0)]
      have hZ : ∀ u ∈ Z, u ≠ s₀ ∧ u ≠ ℓ ∧ G.Adj ℓ.1 u.1 := fun u hu ↦ by
        obtain ⟨s, hs, huZ⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨huC, hadj⟩ := Finset.mem_filter.mp ((hZf_mem s hs).1 huZ)
        obtain ⟨hus, _, huℓ⟩ := mem_cStar_iff.mp huC; exact ⟨hus, huℓ, hadj⟩
      have hold_deg : ∀ v : ↥(st.W : Set (Fin n)), v ≠ ℓ →
          (st.T.neighborSet v).ncard - (cStar st.hsf.1 s₀ ℓ v ∩ Z).card = 1 ∨
            k + 1 ≤ (st.T.neighborSet v).ncard - (cStar st.hsf.1 s₀ ℓ v ∩ Z).card := fun v _ ↦ by
        by_cases hvS : v ∈ S
        · rw [hinter_S v hvS]
          have hvk : k + 1 ≤ (st.T.neighborSet v).ncard := (Finset.mem_filter.mp hvS).2
          have hzb : (Zf v).card ≤ (st.T.neighborSet v).ncard - (k + 1) := (hZf_mem v hvS).2
          right; omega
        · rw [hinter_notS v hvS, Finset.card_empty, Nat.sub_zero]
          exact ncard_neighborSet_eq_one_or_le_of_isStemFreeTree (by omega) st.hsf v
      obtain ⟨st_mid, hW_mid, hdeg_new, hpot_mid⟩ :=
        exists_validState_rewire (by omega) st hℓ hZ (by rw [hr_def]; omega) hold_deg
      have hpot_le : potential k st_mid.T ≤ potential k st.T + 2 * (k - 1) := by
        rw [hpot_mid, hr_def, hZ_card]
        unfold potential
        rw [← Finset.add_sum_erase (a := ℓ) _ _ (Finset.mem_univ ℓ)]
        have hℓ_notS : ℓ ∉ S := by simp [S, hℓ1]; omega
        have hℓ_new : stemDeficit k (1 + r + (k - r)) ≤ k - 1 := by
          simp only [stemDeficit]; split_ifs <;> omega
        have hℓ_old : stemDeficit k (st.T.neighborSet ℓ).ncard = 0 := by
          rw [hℓ1]; simp only [stemDeficit]; split_ifs <;> omega
        let extra : ↥(st.W : Set (Fin n)) → ℕ := fun v ↦ if v ∈ S then (Zf v).card else 0
        have hv_bound : ∀ v ∈ Finset.univ.erase ℓ,
            stemDeficit k ((st.T.neighborSet v).ncard - (cStar st.hsf.1 s₀ ℓ v ∩ Z).card) ≤
              stemDeficit k (st.T.neighborSet v).ncard + extra v := fun v _ ↦ by
          by_cases hvS : v ∈ S
          · rw [hinter_S v hvS]
            have hvk : k + 1 ≤ (st.T.neighborSet v).ncard := (Finset.mem_filter.mp hvS).2
            have hzb : (Zf v).card ≤ (st.T.neighborSet v).ncard - (k + 1) := (hZf_mem v hvS).2
            simp only [extra, hvS, ↓reduceIte, stemDeficit]; split_ifs <;> omega
          · rw [hinter_notS v hvS, Finset.card_empty, Nat.sub_zero]; simp [extra, hvS]
        have hsum_le := Finset.sum_le_sum hv_bound
        rw [Finset.sum_add_distrib] at hsum_le
        have hextra_sum : ∑ v ∈ Finset.univ.erase ℓ, extra v = k - r := by
          have hsub_S : S ⊆ Finset.univ.erase ℓ := fun s hs ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hℓ_notS (h ▸ hs), Finset.mem_univ _⟩
          rw [← Finset.sum_subset hsub_S (fun v _ hv ↦ by simp [extra, hv]),
            Finset.sum_congr rfl (fun v hv ↦ by simp [extra, hv] : ∀ v ∈ S, extra v = (Zf v).card),
            hZf_sum]
        omega
      exact Or.inl (finishRound hk hDR st st_mid hx_NR hr_le hW_mid hdeg_new hpot_le)
    · -- Both Move A and Move B fail: bound `G.degree ℓ.1`
      right
      refine ⟨x, hx_notW, ?_⟩
      have hdisj_A : (S : Set ↥(st.W : Set (Fin n))).PairwiseDisjoint A :=
        fun s₁ _ s₂ _ hne ↦
          (disjoint_cStar st.hsf.1 s₀ ℓ hne).mono (Finset.filter_subset _ _)
            (Finset.filter_subset _ _)
      have hdeg_split : G.degree ℓ.1 = r + 1 + ∑ s ∈ S, (A s).card := by
        rw [← G.card_neighborFinset_eq_degree]
        have hu_eq : G.neighborFinset ℓ.1 =
            (G.neighborFinset ℓ.1 \ st.W) ∪ (G.neighborFinset ℓ.1 ∩ st.W) := by
          ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hdisj_part : Disjoint (G.neighborFinset ℓ.1 \ st.W) (G.neighborFinset ℓ.1 ∩ st.W) :=
          Finset.disjoint_left.mpr fun _ h1 h2 ↦
            (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
        rw [hu_eq, Finset.card_union_of_disjoint hdisj_part]
        let inW : Finset ↥(st.W : Set (Fin n)) := Finset.univ.filter fun u ↦ G.Adj ℓ.1 u.1
        have hinW_card : (G.neighborFinset ℓ.1 ∩ st.W).card = inW.card := by
          have himg : G.neighborFinset ℓ.1 ∩ st.W =
              inW.map ⟨Subtype.val, Subtype.val_injective⟩ := by
            ext y
            simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
              Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Subtype.exists, inW]
            exact ⟨fun ⟨hadj, hyW⟩ ↦ ⟨y, hyW, hadj, rfl⟩,
              fun ⟨_, hyW, hadj, heq⟩ ↦ heq ▸ ⟨hadj, hyW⟩⟩
          rw [himg, Finset.card_map]
        have hs₀_adj : G.Adj ℓ.1 s₀.1 := by
          have : st.T.Adj ℓ s₀ := by
            have : s₀ ∈ st.T.neighborSet ℓ := by simp [hℓ]
            exact this
          exact st.hsub this
        have hinW_eq : inW = insert s₀ (S.biUnion A) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_biUnion, inW, A, mem_cStar_iff, S]
          refine ⟨fun hadj ↦ ?_, ?_⟩
          · by_cases hus : u = s₀
            · exact Or.inl hus
            · have huℓ : u ≠ ℓ := fun h ↦ G.loopless.irrefl ℓ.1 (h ▸ hadj)
              let p := st.hsf.1.treeParent s₀ u
              have huC : u ∈ cStar st.hsf.1 s₀ ℓ p :=
                mem_cStar_iff.mpr ⟨hus, rfl, huℓ⟩
              have hp_deg := ncard_neighborSet_eq_card_cStar_add_one st.hsf.1 hℓ p
              have hc_pos : 1 ≤ (cStar st.hsf.1 s₀ ℓ p).card := Finset.card_pos.mpr ⟨u, huC⟩
              have hp_stem : k + 1 ≤ (st.T.neighborSet p).ncard := by
                rcases ncard_neighborSet_eq_one_or_le_of_isStemFreeTree (by omega) st.hsf p
                  with h1 | hk1
                · omega
                · exact hk1
              exact Or.inr ⟨p, hp_stem, ⟨hus, rfl, huℓ⟩, hadj⟩
          · rintro (rfl | ⟨s, _, _, hadj⟩)
            · exact hs₀_adj
            · exact hadj
        have hs₀_notMem : s₀ ∉ S.biUnion A := by
          simp only [Finset.mem_biUnion, A, Finset.mem_filter, mem_cStar_iff]
          rintro ⟨_, _, ⟨hne, _⟩, _⟩
          exact hne rfl
        rw [hinW_card, hinW_eq, Finset.card_insert_of_notMem hs₀_notMem,
          Finset.card_biUnion hdisj_A]
        change r + ((∑ s ∈ S, (A s).card) + 1) = r + 1 + ∑ s ∈ S, (A s).card
        omega
      let m : ↥(st.W : Set (Fin n)) → ℕ :=
        fun s ↦ min (A s).card ((st.T.neighborSet s).ncard - (k + 1))
      have hsum_m_lt : ∑ s ∈ S, m s < k - r := not_le.mp hMoveB
      have hterm_le : ∀ s ∈ S,
          (A s).card ≤ stemDeficit k (st.T.neighborSet s).ncard + 2 * m s := by
        intro s hs
        have hsk : k + 1 ≤ (st.T.neighborSet s).ncard := (Finset.mem_filter.mp hs).2
        by_cases hlow : (A s).card ≤ (st.T.neighborSet s).ncard - (k + 1)
        · have hm_eq : m s = (A s).card := min_eq_left hlow
          omega
        · have hm_eq : m s = (st.T.neighborSet s).ncard - (k + 1) := min_eq_right (by omega)
          have hms_le : m s ≤ ∑ s' ∈ S, m s' := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hs
          have hnot_sub : ¬ cStar st.hsf.1 s₀ ℓ s ⊆ A s := fun hsubA ↦ hMoveA ⟨s, hs, hsubA⟩
          have hA_sub : A s ⊆ cStar st.hsf.1 s₀ ℓ s := Finset.filter_subset _ _
          have hA_lt : (A s).card < (cStar st.hsf.1 s₀ ℓ s).card :=
            Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hA_sub,
              fun heq ↦ hnot_sub (heq ▸ Finset.Subset.refl _)⟩)
          have hc_eq := ncard_neighborSet_eq_card_cStar_add_one st.hsf.1 hℓ s
          simp only [stemDeficit, hsk, ↓reduceIte]
          omega
      have hsum_A := Finset.sum_le_sum hterm_le
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_A
      have hpot_S : ∑ s ∈ S, stemDeficit k (st.T.neighborSet s).ncard = potential k st.T := by
        unfold potential
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvnotS ↦ ?_
        have hnotk : ¬ k + 1 ≤ (st.T.neighborSet v).ncard := fun hk1 ↦
          hvnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hk1⟩)
        simp [stemDeficit, hnotk]
      have hmin_le : G.minDegree ≤ G.degree ℓ.1 := G.minDegree_le_degree ℓ.1
      omega

private lemma buildTrajectory_aux {n k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) {D_R : ℕ} (hDR : 4 * k - 4 ≤ D_R) :
    ∀ m : ℕ, ∀ st : ValidState G k, IsSaturated st → n - st.W.card ≤ m →
      (∃ st_end : ValidState G k, st_end.W = Finset.univ) ∨
        ∃ (B : ℕ) (seq : Fin (B + 1) → ValidState G k)
          (x_last : Fin n),
          (∀ j : Fin B, Nonempty (StepEdge D_R (seq j.castSucc) (seq j.succ))) ∧
          seq 0 = st ∧
          (∀ i : Fin (B + 1), IsSaturated (seq i)) ∧
          x_last ∉ (seq (Fin.last B)).W ∧
          G.minDegree ≤ 2 * (k - 1) + potential k (seq (Fin.last B)).T
  | m, st, hsat, hm => by
    by_cases huniv : st.W = Finset.univ
    · exact Or.inl ⟨st, huniv⟩
    · rcases stepOrStuck hk hconn hDR st hsat huniv with ⟨st₁, hsat₁, ⟨e⟩⟩ | ⟨x_last, hxlast, hd⟩
      · have hlt : st.W.card < st₁.W.card :=
          Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨e.hsub,
            fun heq ↦ e.hx_notMem (heq ▸ e.hx_mem)⟩)
        have hle_n : st₁.W.card ≤ n := by simpa using Finset.card_le_univ st₁.W
        have hm1 : 1 ≤ m := by omega
        rcases buildTrajectory_aux hk hconn hDR (m - 1) st₁ hsat₁ (by omega) with
          hend | ⟨B, seq, x_last, hedges, hseq0, hsat_all, hxlast, hd⟩
        · exact Or.inl hend
        · refine Or.inr ⟨B + 1, Fin.cons st seq, x_last,
            Fin.cases ⟨by simpa [hseq0] using e⟩ (fun j ↦ by simpa using hedges j),
            rfl, Fin.cases hsat hsat_all, ?_, ?_⟩
          · rw [← Fin.succ_last, Fin.cons_succ]; exact hxlast
          · rw [← Fin.succ_last, Fin.cons_succ]; exact hd
      · exact Or.inr ⟨0, fun _ ↦ st, x_last, Fin.elim0, rfl, fun _ ↦ hsat, hxlast, hd⟩

end PartialStates

/-! ### 4. Minimum-Degree Existence Theorem and HIST Corollaries -/

section MainTheorem

private lemma four_mul_sub_four_le_floor {k δ : ℕ} (hk : 2 ≤ k)
    (hc : stemFreeConst k ^ 2 < (δ : ℝ)) :
    4 * k - 4 ≤ ⌊(δ : ℝ) / (1 + Real.sqrt (2 * ((k : ℝ) - 1)))⌋₊ := by
  let α : ℝ := 1 + Real.sqrt (2 * ((k : ℝ) - 1))
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα_pos : 0 < α := by linarith [Real.sqrt_nonneg (2 * ((k : ℝ) - 1))]
  refine Nat.le_floor ((le_div_iff₀ hα_pos).mpr ?_)
  have hcast : ((4 * k - 4 : ℕ) : ℝ) = 4 * ((k : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : 4 ≤ 4 * k)]; push_cast; ring
  rw [hcast]
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    rw [stemFreeConst_two] at hc
    have hδ17 : 17 ≤ δ := by norm_num at hc; omega
    have hδr : (17 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ17
    change 4 * (((2 : ℕ) : ℝ) - 1) * (1 + Real.sqrt (2 * (((2 : ℕ) : ℝ) - 1))) ≤ (δ : ℝ)
    norm_num
    have hs2 : Real.sqrt 2 ≤ (13 : ℝ) / 4 := by rw [Real.sqrt_le_left (by positivity)]; norm_num
    linarith
  · by_cases hk_eq3 : k = 3
    · subst hk_eq3
      have hc3 := stemFreeConst_sq (k := 3) (by decide); push_cast at hc3
      have hδ30 : (30 : ℝ) < (δ : ℝ) := by linarith [Real.sqrt_nonneg (2 * (3 : ℝ))]
      change 4 * (((3 : ℕ) : ℝ) - 1) * (1 + Real.sqrt (2 * (((3 : ℕ) : ℝ) - 1))) ≤ (δ : ℝ)
      push_cast
      have hs4 : Real.sqrt (2 * (3 - 1)) = 2 := by
        rw [show (2 : ℝ) * (3 - 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    · have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      have hcube : (k : ℝ) ^ 3 < (δ : ℝ) := (cube_lt_stemFreeConst_sq hk).trans hc
      have hsqrt_le : Real.sqrt (2 * ((k : ℝ) - 1)) ≤ (k : ℝ) - 1 := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hα_le : α ≤ (k : ℝ) := by dsimp [α]; linarith
      have hmul_le : 4 * ((k : ℝ) - 1) * α ≤ 4 * ((k : ℝ) - 1) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hα_le (by linarith)
      have hnn : 0 ≤ ((k : ℝ) - 4) * (k : ℝ) := mul_nonneg (by linarith) (by linarith)
      have hid : (k : ℝ) ^ 3 - 4 * ((k : ℝ) - 1) * (k : ℝ) =
          (k : ℝ) * (((k : ℝ) - 4) * (k : ℝ) + 4) := by ring
      nlinarith

private lemma seq_mono {n k B D_R : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {seq : Fin (B + 1) → ValidState G k}
    (e : ∀ j : Fin B, StepEdge D_R (seq j.castSucc) (seq j.succ)) :
    ∀ ⦃i₁ i₂ : Fin (B + 1)⦄, i₁ ≤ i₂ → (seq i₁).W ⊆ (seq i₂).W := by
  intro i₁ i₂ hle
  obtain ⟨d, hd⟩ : ∃ d, i₂.1 = i₁.1 + d := ⟨i₂.1 - i₁.1, by omega⟩
  induction d generalizing i₂ with
  | zero => exact (Fin.ext (by omega) : i₁ = i₂) ▸ Finset.Subset.refl _
  | succ d ih =>
    let j : Fin B := ⟨i₁.1 + d, by omega⟩
    have hj_succ : j.succ = i₂ := Fin.ext (by simp [j, hd, Nat.add_assoc])
    have hj_le : i₁ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (by simp [j])
    exact (ih hj_le (by simp [j])).trans (hj_succ ▸ (e j).hsub)

private lemma potential_last_le {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    ∀ {B D_R : ℕ} (seq : Fin (B + 1) → ValidState G k)
      (_ : ∀ j : Fin B, StepEdge D_R (seq j.castSucc) (seq j.succ)),
      potential k (seq (Fin.last B)).T ≤ potential k (seq 0).T + 2 * (k - 1) * B
  | 0, _, _, _ => by simp [Fin.last]
  | B + 1, D_R, seq, e => by
    have ih := potential_last_le (B := B) (D_R := D_R) (fun i ↦ seq i.castSucc)
      (fun j ↦ e j.castSucc)
    have hstep := (e (Fin.last B)).hpot
    have hsucc : (Fin.last B).succ = Fin.last (B + 1) := Fin.ext (by simp [Fin.last])
    rw [hsucc] at hstep
    change potential k (seq (Fin.last B).castSucc).T ≤
      potential k (seq 0).T + 2 * (k - 1) * B at ih
    have hmul : 2 * (k - 1) * (B + 1) = 2 * (k - 1) * B + 2 * (k - 1) := by ring
    omega

private lemma sum_card_diff_eq {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    ∀ {B D_R : ℕ} (seq : Fin (B + 1) → ValidState G k)
      (_ : ∀ j : Fin B, StepEdge D_R (seq j.castSucc) (seq j.succ)),
      ∑ j : Fin B, ((seq j.succ).W.card - (seq j.castSucc).W.card) =
        (seq (Fin.last B)).W.card - (seq 0).W.card
  | 0, _, _, _ => by simp [Fin.last]
  | B + 1, D_R, seq, e => by
    let emb : Fin B ↪ Fin (B + 1) := ⟨Fin.castSucc, Fin.castSucc_injective B⟩
    have huniv : (Finset.univ : Finset (Fin (B + 1))) =
        insert (Fin.last B) (Finset.univ.map emb) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk, true_and, true_iff, emb]
      exact Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) j
    have hnotMem : Fin.last B ∉ (Finset.univ : Finset (Fin B)).map emb := fun h ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact absurd (congrArg Fin.val hi) (by simp [emb, Fin.last]; omega)
    have ih := sum_card_diff_eq (B := B) (D_R := D_R) (fun i ↦ seq i.castSucc)
      (fun j ↦ e j.castSucc)
    have hsucc : (Fin.last B).succ = Fin.last (B + 1) := Fin.ext (by simp [Fin.last])
    have hle1 : (seq 0).W.card ≤ (seq (Fin.last B).castSucc).W.card :=
      Finset.card_le_card (seq_mono e (Fin.zero_le _))
    have hle2 : (seq (Fin.last B).castSucc).W.card ≤ (seq (Fin.last (B + 1))).W.card :=
      hsucc ▸ Finset.card_le_card (e (Fin.last B)).hsub
    rw [huniv, Finset.sum_insert hnotMem, Finset.sum_map, hsucc]
    simp only [emb, Function.Embedding.coeFn_mk, Fin.castSucc_zero, Fin.succ_castSucc] at ih ⊢
    rw [ih]; omega

private lemma two_mul_alpha_sq_lt_stemFreeConst_sq {k : ℕ} (hk : 2 ≤ k) :
    2 * ((k : ℝ) - 1) * (1 + Real.sqrt (2 * ((k : ℝ) - 1))) ^ 2 < stemFreeConst k ^ 2 := by
  rw [stemFreeConst_sq (by omega)]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : Real.sqrt (2 * ((k : ℝ) - 1)) ^ 2 = 2 * ((k : ℝ) - 1) := Real.sq_sqrt (by linarith)
  have lhs_eq : 2 * ((k : ℝ) - 1) * (1 + Real.sqrt (2 * ((k : ℝ) - 1))) ^ 2 =
      ((k : ℝ) - 1) * (4 * (k : ℝ) - 2 + 4 * Real.sqrt (2 * ((k : ℝ) - 1))) := by
    calc 2 * ((k : ℝ) - 1) * (1 + Real.sqrt (2 * ((k : ℝ) - 1))) ^ 2
        = 2 * ((k : ℝ) - 1) *
            (1 + 2 * Real.sqrt (2 * ((k : ℝ) - 1)) + Real.sqrt (2 * ((k : ℝ) - 1)) ^ 2) := by ring
      _ = ((k : ℝ) - 1) * (4 * (k : ℝ) - 2 + 4 * Real.sqrt (2 * ((k : ℝ) - 1))) := by
          rw [hsq]; ring
  have rhs_eq : (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2 * Real.sqrt (2 * (k : ℝ)) + 2) =
      ((k : ℝ) - 1) * ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 2 * (k : ℝ) * Real.sqrt (2 * (k : ℝ))) := by
    ring
  rw [lhs_eq, rhs_eq]
  refine mul_lt_mul_of_pos_left ?_ (by linarith)
  have hpoly : 4 * (k : ℝ) - 2 < (k : ℝ) ^ 2 + 2 * (k : ℝ) := by
    have : ((k : ℝ) ^ 2 + 2 * (k : ℝ)) - (4 * (k : ℝ) - 2) = ((k : ℝ) - 1) ^ 2 + 1 := by ring
    nlinarith
  have hsqrt_le : 4 * Real.sqrt (2 * ((k : ℝ) - 1)) ≤ 2 * (k : ℝ) * Real.sqrt (2 * (k : ℝ)) :=
    mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (by linarith)
  linarith

private lemma real_round_contradiction {n k δ D_R B B₁ B₂ : ℕ} (hk : 2 ≤ k)
    (hδ1 : 1 ≤ δ) (hδ_n2 : δ + 2 ≤ n)
    (hdeg : stemFreeConst k * Real.sqrt n ≤ (δ : ℝ))
    (hDR_eq : D_R = ⌊(δ : ℝ) / (1 + Real.sqrt (2 * ((k : ℝ) - 1)))⌋₊)
    (hB_split : B₁ + B₂ = B) (hδ_le_B : δ ≤ 2 * (k - 1) * (B + 1))
    (hT1 : B₁ * (D_R + 1) ≤ n - δ - 2)
    (hT2 : B₂ * (δ + 1 - D_R) ≤ (2 * k - 2) * (n - 2)) : False := by
  let α : ℝ := 1 + Real.sqrt (2 * ((k : ℝ) - 1))
  have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
  have hs_pos : 0 < Real.sqrt (2 * ((k : ℝ) - 1)) := Real.sqrt_pos.mpr (by linarith)
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_sub : α - 1 = Real.sqrt (2 * ((k : ℝ) - 1)) := by dsimp [α]; ring
  have hα_sub_sq : (α - 1) ^ 2 = 2 * ((k : ℝ) - 1) := by rw [hα_sub, Real.sq_sqrt (by linarith)]
  have hDR_lt : (δ : ℝ) / α < (D_R : ℝ) + 1 := hDR_eq ▸ Nat.lt_floor_add_one _
  have hDR_le : (D_R : ℝ) ≤ (δ : ℝ) / α := hDR_eq ▸ Nat.floor_le (by positivity)
  have hDR_le_δ : D_R ≤ δ := by
    exact_mod_cast (hDR_le.trans (div_le_self hδ_pos.le (by dsimp [α]; linarith)))
  have hB1_real : (B₁ : ℝ) * (δ : ℝ) ≤ ((n : ℝ) - (δ : ℝ) - 2) * α := by
    have h1 : ((B₁ * (D_R + 1) : ℕ) : ℝ) ≤ ((n - δ - 2 : ℕ) : ℝ) := by exact_mod_cast hT1
    have hsub_eq : ((n - δ - 2 : ℕ) : ℝ) = (n : ℝ) - (δ : ℝ) - 2 := by
      have hr : ((n - δ - 2 : ℕ) : ℝ) + (δ : ℝ) + 2 = (n : ℝ) := by
        exact_mod_cast (show n - δ - 2 + δ + 2 = n by omega)
      linarith
    push_cast at h1; rw [hsub_eq] at h1
    have hle_div : (B₁ : ℝ) * ((δ : ℝ) / α) ≤ (B₁ : ℝ) * ((D_R : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hDR_lt.le (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right (hle_div.trans h1) hα_pos.le
    have hcancel : (B₁ : ℝ) * ((δ : ℝ) / α) * α = (B₁ : ℝ) * (δ : ℝ) := by field_simp
    linarith
  have hB2_real : (B₂ : ℝ) * (δ : ℝ) ≤ (α - 1) * ((n : ℝ) - 2) * α := by
    have h1 : ((B₂ * (δ + 1 - D_R) : ℕ) : ℝ) ≤ (((2 * k - 2) * (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast hT2
    have hs1 : ((δ + 1 - D_R : ℕ) : ℝ) = (δ : ℝ) + 1 - (D_R : ℝ) := by
      rw [Nat.cast_sub (by omega : D_R ≤ δ + 1)]; push_cast; ring
    have hs2 : ((2 * k - 2 : ℕ) : ℝ) = 2 * ((k : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]; push_cast; ring
    have hs3 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; rfl
    push_cast at h1; rw [hs1, hs2, hs3] at h1
    have hgap : (δ : ℝ) * (α - 1) / α ≤ (δ : ℝ) + 1 - (D_R : ℝ) := by
      have hd : (δ : ℝ) - (δ : ℝ) / α = (δ : ℝ) * (α - 1) / α := by field_simp
      linarith
    have hle_div : (B₂ : ℝ) * ((δ : ℝ) * (α - 1) / α) ≤ (B₂ : ℝ) * ((δ : ℝ) + 1 - (D_R : ℝ)) :=
      mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right (hle_div.trans h1) hα_pos.le
    have hcancel : (B₂ : ℝ) * ((δ : ℝ) * (α - 1) / α) * α =
        (B₂ : ℝ) * (δ : ℝ) * (α - 1) := by field_simp
    rw [hcancel, ← hα_sub_sq] at hmul
    nlinarith [show 0 < α - 1 by rw [hα_sub]; exact hs_pos]
  have hBr : (B : ℝ) = (B₁ : ℝ) + (B₂ : ℝ) := by exact_mod_cast hB_split.symm
  have hB_δ_lt : (B : ℝ) * (δ : ℝ) + (δ : ℝ) < α ^ 2 * (n : ℝ) := by
    have hid : ((n : ℝ) - (δ : ℝ) - 2) * α + (α - 1) * ((n : ℝ) - 2) * α =
        α ^ 2 * ((n : ℝ) - 2) - α * (δ : ℝ) := by ring
    have hBδ : (B : ℝ) * (δ : ℝ) = (B₁ : ℝ) * (δ : ℝ) + (B₂ : ℝ) * (δ : ℝ) := by rw [hBr]; ring
    have hsum : (B : ℝ) * (δ : ℝ) ≤ α ^ 2 * ((n : ℝ) - 2) - α * (δ : ℝ) := by linarith
    nlinarith [sq_pos_of_pos hα_pos, show 0 < α - 1 by rw [hα_sub]; exact hs_pos]
  have hδ_le_Br : (δ : ℝ) ≤ 2 * ((k : ℝ) - 1) * ((B : ℝ) + 1) := by
    have h1 : (δ : ℝ) ≤ ((2 * (k - 1) * (B + 1) : ℕ) : ℝ) := by exact_mod_cast hδ_le_B
    have h2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    push_cast at h1; rw [h2] at h1; exact h1
  have hδ_sq_lt_α : (δ : ℝ) ^ 2 < 2 * ((k : ℝ) - 1) * α ^ 2 * (n : ℝ) := by
    have hδ_sq_le : (δ : ℝ) ^ 2 ≤ 2 * ((k : ℝ) - 1) * ((B : ℝ) * (δ : ℝ) + (δ : ℝ)) := by nlinarith
    linarith [mul_lt_mul_of_pos_left hB_δ_lt (show 0 < 2 * ((k : ℝ) - 1) by linarith)]
  have hα_n_lt_ck : 2 * ((k : ℝ) - 1) * α ^ 2 * (n : ℝ) < stemFreeConst k ^ 2 * (n : ℝ) :=
    mul_lt_mul_of_pos_right (two_mul_alpha_sq_lt_stemFreeConst_sq hk) hn_pos
  have hck_n_le_δ_sq : stemFreeConst k ^ 2 * (n : ℝ) ≤ (δ : ℝ) ^ 2 := by
    have hck_nn : 0 ≤ stemFreeConst k := by linarith [two_lt_stemFreeConst hk]
    have hnn : 0 ≤ stemFreeConst k * Real.sqrt n := mul_nonneg hck_nn (Real.sqrt_nonneg _)
    have hsq_lhs : (stemFreeConst k * Real.sqrt n) ^ 2 = stemFreeConst k ^ 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    nlinarith
  linarith

private lemma exists_fin_spanningStemFreeTree {n k : ℕ} (hk : 2 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : stemFreeConst k * Real.sqrt n ≤ (G.minDegree : ℝ)) :
    ∃ T : SimpleGraph (Fin n), G.IsSpanningStemFreeTree k T := by
  have : Nonempty (Fin n) := hconn.nonempty
  have hn1 : 1 ≤ n := Fin.pos hconn.nonempty.some
  set δ := G.minDegree
  have hδ_lt_n : δ < n := by simpa using G.minDegree_lt_card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hck_pos : 0 < stemFreeConst k := by linarith [two_lt_stemFreeConst hk]
  have hck_sq_lt : stemFreeConst k ^ 2 < (δ : ℝ) := by
    have hδ_lt_nr : (δ : ℝ) < (n : ℝ) := by exact_mod_cast hδ_lt_n
    have hsq_n : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hlt_s : stemFreeConst k < Real.sqrt n := by nlinarith [Real.sqrt_pos.mpr hn_pos]
    nlinarith [mul_lt_mul_of_pos_left hlt_s hck_pos]
  have hδ17 : 17 ≤ δ := by
    have h16n : 16 < δ := by exact_mod_cast (show (16 : ℝ) < (δ : ℝ) by
      nlinarith [four_le_stemFreeConst hk])
    omega
  have hcube_lt : k ^ 3 < δ := by exact_mod_cast ((cube_lt_stemFreeConst_sq hk).trans hck_sq_lt)
  have h2k_le : 2 * k ≤ δ := by
    have : 2 * k ≤ k * k * k := by nlinarith [Nat.mul_le_mul hk hk]
    have hpow : k ^ 3 = k * k * k := by ring
    omega
  by_cases hfull : δ = n - 1
  · have htop : G = ⊤ := by
      ext u v; simp only [top_adj]; refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
      have hdeg_u : ¬ G.degree u < Fintype.card (Fin n) - 1 := by
        have := G.minDegree_le_degree u; rw [Fintype.card_fin]; omega
      exact (G.degree_lt_card_sub_one u).not_left.mp hdeg_u huv
    exact htop ▸ exists_isSpanningStemFreeTree_top (by rw [Fintype.card_fin]; omega)
  · let D_R : ℕ := ⌊(δ : ℝ) / (1 + Real.sqrt (2 * ((k : ℝ) - 1)))⌋₊
    have hDR : 4 * k - 4 ≤ D_R := four_mul_sub_four_le_floor hk hck_sq_lt
    obtain ⟨r₀, st₀, hsat₀, hcard₀, hr₀_mem, hr₀_nbhd, hpot₀⟩ :=
      initState_exists hk hn1 hδ17 h2k_le
    rcases buildTrajectory_aux hk hconn hDR (n - st₀.W.card) st₀ hsat₀ le_rfl with
      ⟨st_end, huniv⟩ | ⟨B, seq, x_last, hedges, hseq0, hsat_all, hxlast, hdeg_stuck⟩
    · let eqv : ↥(st_end.W : Set (Fin n)) ≃ Fin n :=
        ⟨Subtype.val, fun x ↦ ⟨x, huniv ▸ Finset.mem_univ x⟩,
          fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
      refine ⟨st_end.T.map eqv.toEmbedding, ?_,
        (Iso.map eqv st_end.T).isStemFreeTree_iff.mp st_end.hsf⟩
      rintro x y ⟨_, u, v, huv, rfl, rfl⟩; exact st_end.hsub huv
    · exfalso
      let e : ∀ j : Fin B, StepEdge D_R (seq j.castSucc) (seq j.succ) := fun j ↦ (hedges j).some
      have hpot_last := potential_last_le seq e
      rw [hseq0, hpot₀, Nat.zero_add] at hpot_last
      have hδ_le_B : δ ≤ 2 * (k - 1) * (B + 1) := by
        have : 2 * (k - 1) + 2 * (k - 1) * B = 2 * (k - 1) * (B + 1) := by ring
        omega
      let T₁ : Finset (Fin B) :=
        Finset.univ.filter fun j ↦ D_R ≤ (G.neighborFinset (e j).x \ (seq j.castSucc).W).card
      let T₂ : Finset (Fin B) :=
        Finset.univ.filter fun j ↦ ¬ D_R ≤ (G.neighborFinset (e j).x \ (seq j.castSucc).W).card
      have hB_split : T₁.card + T₂.card = B := by
        have hu : T₁ ∪ T₂ = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T₁, T₂]
          exact iff_true_intro (em _)
        have hd : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hc := Finset.card_union_of_disjoint hd
        rw [hu, Finset.card_univ, Fintype.card_fin] at hc; exact hc.symm
      have hType1_nat : T₁.card * (D_R + 1) ≤ n - δ - 2 := by
        have h1 : T₁.card * (D_R + 1) ≤
            ∑ j ∈ T₁, ((seq j.succ).W.card - (seq j.castSucc).W.card) := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hstep1 := (e j).htype1 (Finset.mem_filter.mp hj).2; omega
        have h2 : ∑ j ∈ T₁, ((seq j.succ).W.card - (seq j.castSucc).W.card) ≤
            ∑ j : Fin B, ((seq j.succ).W.card - (seq j.castSucc).W.card) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        rw [sum_card_diff_eq seq e, hseq0] at h2
        have hlast_le := Finset.card_le_card (s := (seq (Fin.last B)).W)
          (t := Finset.univ.erase x_last) fun y hy ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hxlast (h ▸ hy), Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem (Finset.mem_univ x_last), Finset.card_univ,
          Fintype.card_fin] at hlast_le
        omega
      have hx_inj : Function.Injective fun j : Fin B ↦ (e j).x := fun j₁ j₂ heq ↦ by
        change (e j₁).x = (e j₂).x at heq
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exact absurd (heq ▸ seq_mono e (Fin.succ_le_castSucc_iff.mpr hlt) (e j₁).hx_mem)
            (e j₂).hx_notMem
        · rfl
        · exact absurd (heq.symm ▸ seq_mono e (Fin.succ_le_castSucc_iff.mpr hgt) (e j₂).hx_mem)
            (e j₁).hx_notMem
      let U : Finset (Fin n) := (Finset.univ.erase x_last).erase r₀
      have hr₀_ne_last : r₀ ≠ x_last := fun h ↦
        hxlast (h ▸ seq_mono e (Fin.zero_le _) (hseq0.symm ▸ hr₀_mem))
      have hU_card : U.card = n - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr₀_ne_last, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ x_last), Finset.card_univ, Fintype.card_fin]
        omega
      let F : Fin B → Finset (Fin n) := fun j ↦ G.neighborFinset (e j).x ∩ (seq j.castSucc).W
      have hF_sub_U : ∀ j ∈ T₂, F j ⊆ U := fun j _ w hw ↦ by
        obtain ⟨hw_adj, hw_W⟩ := Finset.mem_inter.mp hw
        have hw_ne_xlast : w ≠ x_last := fun h ↦ hxlast (h ▸ seq_mono e (Fin.le_last _) hw_W)
        have hw_ne_r₀ : w ≠ r₀ := fun h ↦ by
          have hadj_r₀ : (e j).x ∈ G.neighborFinset r₀ :=
            (G.mem_neighborFinset r₀ _).mpr ((G.mem_neighborFinset _ _).mp (h ▸ hw_adj)).symm
          exact (e j).hx_notMem (seq_mono e (Fin.zero_le _) (hseq0.symm ▸ hr₀_nbhd hadj_r₀))
        exact Finset.mem_erase.mpr ⟨hw_ne_r₀, Finset.mem_erase.mpr ⟨hw_ne_xlast, Finset.mem_univ _⟩⟩
      have hType2_nat : T₂.card * (δ + 1 - D_R) ≤ (2 * k - 2) * (n - 2) := by
        have hlow : T₂.card * (δ + 1 - D_R) ≤ ∑ j ∈ T₂, (F j).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : (G.neighborFinset (e j).x \ (seq j.castSucc).W).card < D_R :=
            not_le.mp (Finset.mem_filter.mp hj).2
          have hpart : G.neighborFinset (e j).x =
              (G.neighborFinset (e j).x \ (seq j.castSucc).W) ∪ F j := by
            ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, F]; tauto
          have hdisj_p : Disjoint (G.neighborFinset (e j).x \ (seq j.castSucc).W) (F j) :=
            Finset.disjoint_left.mpr fun _ h1 h2 ↦
              (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
          have hcard_p := Finset.card_union_of_disjoint hdisj_p
          rw [← hpart, G.card_neighborFinset_eq_degree] at hcard_p
          have hdeg_ge : δ ≤ G.degree (e j).x := G.minDegree_le_degree _; omega
        have hswap : ∑ j ∈ T₂, (F j).card =
            ∑ w ∈ U, (T₂.filter fun j ↦ w ∈ F j).card := by
          have hlhs : ∀ j ∈ T₂, (F j).card = ∑ w ∈ U, if w ∈ F j then 1 else 0 := fun j hj ↦ by
            rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y; simp only [Finset.mem_filter]
            exact ⟨fun h ↦ ⟨hF_sub_U j hj h, h⟩, fun h ↦ h.2⟩
          rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
        have hhigh : ∑ w ∈ U, (T₂.filter fun j ↦ w ∈ F j).card ≤ (2 * k - 2) * U.card := by
          rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun w _ ↦ ?_
          set J := T₂.filter fun j ↦ w ∈ F j
          by_cases hJ : J.Nonempty
          · let j₀ := J.min' hJ
            obtain ⟨hw_adj0, hw_W0⟩ :=
              Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.min'_mem J hJ)).2
            let w_v : ↥((seq j₀.castSucc).W : Set (Fin n)) := ⟨w, hw_W0⟩
            have hw_leaf0 : ((seq j₀.castSucc).T.neighborSet w_v).ncard = 1 := by
              have hW3 := (seq j₀.castSucc).hcard
              rcases ncard_neighborSet_eq_one_or_le_of_isStemFreeTree (by omega)
                (seq j₀.castSucc).hsf w_v with h1 | hk1
              · exact h1
              · exact absurd ((seq j₀.castSucc).hisol w_v hk1
                  ((G.mem_neighborFinset _ _).mp hw_adj0).symm) (e j₀).hx_notMem
            refine (Finset.card_le_card_of_injOn (fun j ↦ (e j).x) (fun j hj ↦ ?_)
              (fun _ _ _ _ h ↦ hx_inj h)).trans (hsat_all j₀.castSucc w_v hw_leaf0)
            have hj_le := Fin.castSucc_le_castSucc_iff.mpr (Finset.min'_le J j hj)
            have hwF := (Finset.mem_inter.mp (Finset.mem_filter.mp hj).2).1
            exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w _).mpr
              ((G.mem_neighborFinset _ _).mp hwF).symm,
              fun hm ↦ (e j).hx_notMem (seq_mono e hj_le hm)⟩
          · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.card_empty]; omega
        exact hU_card ▸ hlow.trans (hswap ▸ hhigh)
      exact real_round_contradiction hk (by omega) (by omega) hdeg rfl hB_split hδ_le_B
        hType1_nat hType2_nat

/-- For every integer `k ≥ 2`, every finite connected simple graph `G` satisfying
`c_k · √|V| ≤ δ(G)` with `c_k = SimpleGraph.stemFreeConst k` admits a `[2, k]`-spanning tree. -/
theorem exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree
    {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hdeg : stemFreeConst k * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ)) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map eV.toEmbedding
  let eIso : G ≃g G' := Iso.map eV G
  rw [eIso.minDegree_eq] at hdeg
  exact eIso.exists_isSpanningStemFreeTree_iff.mpr
    (exists_fin_spanningStemFreeTree hk G' (eIso.connected_iff.mp hconn) hdeg)

/-- Every finite connected simple graph `G` satisfying `4 · √|V| ≤ δ(G)` admits a
homeomorphically irreducible spanning tree (HIST). -/
theorem exists_isHIST_of_four_mul_sqrt_le_minDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hdeg : 4 * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ)) :
    ∃ T : SimpleGraph V, G.IsHIST T := by
  simp_rw [← isSpanningStemFreeTree_two_iff_isHIST]
  refine exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree (by decide) G hconn ?_
  simpa [stemFreeConst_two] using hdeg

/-- Every finite connected simple graph `G` satisfying `4 · √(2|V|) ≤ δ(G)` admits a
homeomorphically irreducible spanning tree (HIST). -/
theorem exists_isHIST_of_four_mul_sqrt_two_mul_le_minDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hdeg : 4 * Real.sqrt (2 * (Fintype.card V : ℝ)) ≤ (G.minDegree : ℝ)) :
    ∃ T : SimpleGraph V, G.IsHIST T := by
  refine exists_isHIST_of_four_mul_sqrt_le_minDegree G hconn ?_
  have hnn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hle : Real.sqrt (Fintype.card V) ≤ Real.sqrt (2 * (Fintype.card V : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

end MainTheorem

/-! ### 5. Minimal-Order Sharpness Witness at `|V| = 18` -/

section Witnesses

/-- At the minimal non-vacuous order `|V| = 18`, the complete graph `⊤ : SimpleGraph (Fin 18)`
satisfies `4 · √|Fin 18| ≤ δ(⊤) = 17` (`16 · 18 = 288 ≤ 289 = 17²`). -/
theorem four_mul_sqrt_card_le_minDegree_top_fin_eighteen :
    4 * Real.sqrt (Fintype.card (Fin 18)) ≤ ((⊤ : SimpleGraph (Fin 18)).minDegree : ℝ) := by
  rw [minDegree_top, Fintype.card_fin]
  push_cast
  have h : Real.sqrt 18 ≤ (17 : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]; norm_num
  linarith

/-- Non-vacuous witness of `SimpleGraph.exists_isHIST_of_four_mul_sqrt_le_minDegree` on
`⊤ : SimpleGraph (Fin 18)`. -/
theorem exists_isHIST_top_fin_eighteen :
    ∃ T : SimpleGraph (Fin 18), (⊤ : SimpleGraph (Fin 18)).IsHIST T :=
  exists_isHIST_of_four_mul_sqrt_le_minDegree (⊤ : SimpleGraph (Fin 18)) connected_top
    four_mul_sqrt_card_le_minDegree_top_fin_eighteen

end Witnesses

end SimpleGraph
