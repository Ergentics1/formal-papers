module

public import PaperLib.Combinatorics.PowerDomination.Forts
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat

/-!
# Low-Degree Propagation, Complete Bipartite Power Domination, and Spider Covers

This module extends `PaperLib.Combinatorics.PowerDomination.Basic` (via
`PaperLib.Combinatorics.PowerDomination.Forts`) with propagation along paths of degree at most `2`,
exact power domination characterizations for complete bipartite graphs, spider covers and the spider
number of a simple graph, and the theorem of Haynes, Hedetniemi, Hedetniemi, and Henning (2002,
Theorem 12) equating the power domination number and the spider number on every finite tree.

## Main declarations

- `SimpleGraph.closedNeighborSet_subset_of_walk_deg_le_two`,
  `SimpleGraph.isPowerDominatingSet_singleton_of_deg_le_two`,
  `SimpleGraph.powerDomNumber_eq_one_of_deg_le_two`: propagation along low-degree paths and
  `γ_P = 1` on connected graphs of maximum degree at most `2`.
- `SimpleGraph.isPowerDominatingSet_completeBipartiteGraph_iff`,
  `SimpleGraph.powerDomNumber_completeBipartiteGraph`: power dominating sets and `γ_P(K_{n,m}) = 2`
  for `n, m ≥ 3`.
- `SimpleGraph.IsSpider`, `SimpleGraph.IsSpiderCover`, `SimpleGraph.spiderNumber`,
  `SimpleGraph.isSpiderCover_singletons`, `SimpleGraph.exists_isSpiderCover_ncard_eq`: spiders,
  spider covers, and the spider number `sp(G)`.
- `SimpleGraph.IsTree.powerDomNumber_eq_spiderNumber`: for every finite tree `T`,
  `T.powerDomNumber = T.spiderNumber`.
-/

public section

namespace SimpleGraph

universe u

variable {V : Type u}

/-! ### Propagation along degree-at-most-2 paths and closed-set invariance -/

/-- If `C` is closed under zero forcing in `G` and contains `N[u]`, and `p` is a path from `u` to
`v` whose every non-initial vertex has degree at most `2`, then `N[v] ⊆ C`. -/
theorem closedNeighborSet_subset_of_walk_deg_le_two {G : SimpleGraph V}
    {C : Set V} (hC : G.zeroForcingStep C = C) {u v : V} (hu : G.closedNeighborSet u ⊆ C)
    (p : G.Walk u v) (hp : p.IsPath)
    (hdeg : ∀ x ∈ p.support.tail, (G.neighborSet x).encard ≤ 2) :
    G.closedNeighborSet v ⊆ C := by
  classical
  have hmem_of_deg2 : ∀ {a x : V}, a ∈ C → x ∈ C → G.Adj a x →
      (G.neighborSet x).encard ≤ 2 → G.closedNeighborSet x ⊆ C := by
    intro a x ha hx hax hdx y hy
    rw [mem_closedNeighborSet] at hy
    rcases hy with rfl | hxy
    · exact hx
    · by_cases hya : y = a
      · exact hya ▸ ha
      · by_contra hyC
        have hzf : G.ZeroForces C x y := by
          rw [zeroForces_iff]
          refine ⟨hx, hyC, hxy, fun w hxw hw ↦ ?_⟩
          by_contra hwy
          have hwa : w ≠ a := fun h ↦ hw (h ▸ ha)
          have hsub : ({a, y, w} : Set V) ⊆ G.neighborSet x := by
            intro z hz
            rcases hz with rfl | rfl | rfl
            · exact hax.symm
            · exact hxy
            · exact hxw
          have hcard3 : ({a, y, w} : Set V).encard = 3 := by
            rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_singleton]
            · norm_num
            · exact fun h ↦ hwy (Set.mem_singleton_iff.mp h).symm
            · simp [Ne.symm hya, Ne.symm hwa]
          have hle := Set.encard_le_encard hsub
          rw [hcard3] at hle
          exact absurd (hle.trans hdx) (by decide)
        have hmem : y ∈ G.zeroForcingStep C :=
          (mem_zeroForcingStep G C y).mpr (Or.inr ⟨x, hzf⟩)
        rw [hC] at hmem
        exact hyC hmem
  cases p with
  | nil => exact hu
  | cons hadj p' =>
    rename_i u₁
    have hu₁_cn : G.closedNeighborSet u₁ ⊆ C :=
      hmem_of_deg2 (hu (self_mem_closedNeighborSet G u))
        (hu ((mem_closedNeighborSet G u u₁).mpr (Or.inr hadj))) hadj (hdeg u₁ (by simp))
    have hp' : p'.IsPath := hp.of_cons
    have hdeg' : ∀ x ∈ p'.support.tail, (G.neighborSet x).encard ≤ 2 :=
      fun x hx ↦ hdeg x (by rw [Walk.support_cons, List.tail_cons]; exact List.mem_of_mem_tail hx)
    clear hu hadj hp hdeg
    induction p' with
    | nil => exact hu₁_cn
    | @cons x y z hxy q ih =>
      have hy_cn : G.closedNeighborSet y ⊆ C :=
        hmem_of_deg2 (hu₁_cn (self_mem_closedNeighborSet G x))
          (hu₁_cn ((mem_closedNeighborSet G x y).mpr (Or.inr hxy))) hxy (hdeg' y (by simp))
      exact ih hy_cn hp'.of_cons (fun t ht ↦
        hdeg' t (by rw [Walk.support_cons, List.tail_cons]; exact List.mem_of_mem_tail ht))

/-- In a finite connected graph with maximum degree at most `2`, every singleton is a power
dominating set. -/
theorem isPowerDominatingSet_singleton_of_deg_le_two [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, (G.neighborSet v).encard ≤ 2) (x : V) :
    G.IsPowerDominatingSet {x} := by
  classical
  rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff]
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨p⟩ := hconn x v
  let q := p.toPath
  have hC := G.zeroForcingStep_zeroForcingClosure (G.setClosedNeighborSet {x})
  have hx : G.closedNeighborSet x ⊆ G.zeroForcingClosure (G.setClosedNeighborSet {x}) := by
    rw [← setClosedNeighborSet_singleton]
    exact subset_zeroForcingClosure G _
  exact closedNeighborSet_subset_of_walk_deg_le_two hC hx q.1 q.2 (fun y _ ↦ hdeg y)
    (self_mem_closedNeighborSet G v)

/-- The power domination number of a finite connected graph with maximum degree at most `2` is `1`.
-/
theorem powerDomNumber_eq_one_of_deg_le_two [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, (G.neighborSet v).encard ≤ 2) :
    G.powerDomNumber = 1 := by
  obtain ⟨x⟩ := hconn.nonempty
  apply le_antisymm
  · simpa using G.powerDomNumber_le_of_isPowerDominatingSet
      (isPowerDominatingSet_singleton_of_deg_le_two hconn hdeg x)
  · exact @one_le_powerDomNumber _ _ hconn.nonempty G

/-! ### Complete bipartite graphs -/

private def completeBipartiteGraphSymm (n m : ℕ) :
    completeBipartiteGraph (Fin n) (Fin m) ≃g completeBipartiteGraph (Fin m) (Fin n) where
  toEquiv := Equiv.sumComm (Fin n) (Fin m)
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [completeBipartiteGraph_adj]

private lemma not_isPowerDominatingSet_completeBipartiteGraph_of_inl_only {n m : ℕ}
    (S : Set (Fin n ⊕ Fin m)) (hX : ∃ x : Fin n, Sum.inl x ∈ S)
    (hY : ∀ y : Fin m, Sum.inr y ∉ S) (hltX : (S ∩ Set.range Sum.inl).ncard < n - 1) :
    ¬ (completeBipartiteGraph (Fin n) (Fin m)).IsPowerDominatingSet S := by
  classical
  set G := completeBipartiteGraph (Fin n) (Fin m)
  intro hS
  have hB : G.setClosedNeighborSet S = S ∪ Set.range Sum.inr := by
    ext v
    rw [mem_setClosedNeighborSet]
    cases v with
    | inl x =>
      simp only [Set.mem_union, Set.mem_range, reduceCtorEq, exists_false, or_false]
      refine ⟨fun h ↦ h.elim id ?_, Or.inl⟩
      rintro ⟨w, hw, hadj⟩
      cases w with
      | inl _ => simp [G, completeBipartiteGraph_adj] at hadj
      | inr y => exact absurd hw (hY y)
    | inr y =>
      simp only [Set.mem_union, Set.mem_range, Sum.inr.injEq, exists_eq, or_true, iff_true]
      obtain ⟨x, hx⟩ := hX
      exact Or.inr ⟨Sum.inl x, hx, by simp [G, completeBipartiteGraph_adj]⟩
  let A : Finset (Fin n) := Finset.univ.filter (fun x ↦ Sum.inl x ∉ S)
  have hcardA : 2 ≤ A.card := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun x ↦ Sum.inl x ∈ S)
    have heq : (Finset.univ.filter (fun x : Fin n ↦ Sum.inl x ∈ S)).card =
        (S ∩ Set.range Sum.inl).ncard := by
      rw [← Set.ncard_coe_finset]
      have himg : Sum.inl '' ((Finset.univ.filter (fun x : Fin n ↦ Sum.inl x ∈ S) :
          Finset (Fin n)) : Set (Fin n)) = S ∩ Set.range Sum.inl := by
        ext v; cases v <;> simp
      rw [← himg, Set.ncard_image_of_injective _ Sum.inl_injective]
    simp only [Finset.card_univ, Fintype.card_fin] at hcomp
    have hA_card : A.card = ({a ∈ (Finset.univ : Finset (Fin n)) | ¬ Sum.inl a ∈ S}).card := rfl
    omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hx₁' : Sum.inl x₁ ∉ S := (Finset.mem_filter.mp hx₁).2
  have hx₂' : Sum.inl x₂ ∉ S := (Finset.mem_filter.mp hx₂).2
  have hclosed : G.zeroForcingStep (S ∪ Set.range Sum.inr) = S ∪ Set.range Sum.inr := by
    apply Set.Subset.antisymm _ (subset_zeroForcingStep G _)
    intro v hv
    rw [mem_zeroForcingStep] at hv
    rcases hv with hv | ⟨u, hu⟩
    · exact hv
    · obtain ⟨_, hvB, huv, huniq⟩ := (zeroForces_iff G _ u v).mp hu
      cases u with
      | inl _ =>
        cases v with
        | inl _ => simp [G, completeBipartiteGraph_adj] at huv
        | inr y => exact absurd (Or.inr ⟨y, rfl⟩) hvB
      | inr _ =>
        have h1 := huniq (Sum.inl x₁) (by simp [G, completeBipartiteGraph_adj]) (by simp [hx₁'])
        have h2 := huniq (Sum.inl x₂) (by simp [G, completeBipartiteGraph_adj]) (by simp [hx₂'])
        exact absurd (Sum.inl.inj (h1.trans h2.symm)) hne
  have hcl : G.zeroForcingClosure (S ∪ Set.range Sum.inr) = S ∪ Set.range Sum.inr := by
    rw [← zeroForcingStep_iterate_natCard_eq_zeroForcingClosure]
    have hiter : ∀ t, (G.zeroForcingStep)^[t] (S ∪ Set.range Sum.inr) = S ∪ Set.range Sum.inr := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih, hclosed]
    exact hiter _
  rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff, hB, hcl] at hS
  have hmem : Sum.inl x₁ ∈ S ∪ Set.range Sum.inr := by rw [hS]; trivial
  simp [hx₁'] at hmem

private lemma isPowerDominatingSet_completeBipartiteGraph_of_inl_large {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) {S : Set (Fin n ⊕ Fin m)}
    (hX : n - 1 ≤ (S ∩ Set.range Sum.inl).ncard) :
    (completeBipartiteGraph (Fin n) (Fin m)).IsPowerDominatingSet S := by
  classical
  set G := completeBipartiteGraph (Fin n) (Fin m)
  obtain ⟨_, hxS, x₀, rfl⟩ :=
    Set.nonempty_of_ncard_ne_zero (by omega : (S ∩ Set.range Sum.inl).ncard ≠ 0)
  rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff]
  apply Set.eq_univ_of_forall
  intro v
  have hB_inr : ∀ y : Fin m, Sum.inr y ∈ G.setClosedNeighborSet S := fun y ↦
    (mem_setClosedNeighborSet G S _).mpr
      (Or.inr ⟨Sum.inl x₀, hxS, by simp [G, completeBipartiteGraph_adj]⟩)
  cases v with
  | inr y => exact subset_zeroForcingClosure G _ (hB_inr y)
  | inl x =>
    by_cases hx : Sum.inl x ∈ G.setClosedNeighborSet S
    · exact subset_zeroForcingClosure G _ hx
    · apply zeroForcingStep_subset_zeroForcingClosure
      rw [mem_zeroForcingStep]
      refine Or.inr ⟨Sum.inr ⟨0, by omega⟩, (zeroForces_iff _ _ _ _).mpr
        ⟨hB_inr ⟨0, by omega⟩, hx, by simp [G, completeBipartiteGraph_adj], ?_⟩⟩
      intro w hadj hw
      cases w with
      | inr _ => simp [G, completeBipartiteGraph_adj] at hadj
      | inl x' =>
        by_contra hne
        have hxx' : x' ≠ x := fun h ↦ hne (congrArg Sum.inl h)
        have hnotS : Sum.inl x ∉ S := fun h ↦
          hx ((mem_setClosedNeighborSet G S _).mpr (Or.inl h))
        have hnotS' : Sum.inl x' ∉ S := fun h ↦
          hw ((mem_setClosedNeighborSet G S _).mpr (Or.inl h))
        have hsub : S ∩ Set.range Sum.inl ⊆ Set.range Sum.inl \ {Sum.inl x, Sum.inl x'} := by
          rintro _ ⟨hmem, z, rfl⟩
          exact ⟨⟨z, rfl⟩, fun h ↦ h.elim (fun h1 ↦ hnotS (h1 ▸ hmem))
            (fun h2 ↦ hnotS' (h2 ▸ hmem))⟩
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hcard_range : (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin m)).ncard = n := by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective,
            Set.ncard_univ, Nat.card_fin]
        have hpair : ({Sum.inl x, Sum.inl x'} : Set (Fin n ⊕ Fin m)) ⊆ Set.range Sum.inl := by
          rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩
        rw [Set.ncard_sdiff hpair (Set.toFinite _), hcard_range,
          Set.ncard_pair (fun h ↦ hxx' (Sum.inl.inj h).symm)] at hle
        omega

/-- Characterization of power dominating sets of a complete bipartite graph `K_{n,m}` with
`n, m ≥ 2`. -/
theorem isPowerDominatingSet_completeBipartiteGraph_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (S : Set (Fin n ⊕ Fin m)) :
    (completeBipartiteGraph (Fin n) (Fin m)).IsPowerDominatingSet S ↔
      ((∃ x : Fin n, Sum.inl x ∈ S) ∧ (∃ y : Fin m, Sum.inr y ∈ S)) ∨
      n - 1 ≤ (S ∩ Set.range Sum.inl).ncard ∨
      m - 1 ≤ (S ∩ Set.range Sum.inr).ncard := by
  let e := completeBipartiteGraphSymm n m
  have himg_inr : (e '' S ∩ Set.range Sum.inl).ncard = (S ∩ Set.range Sum.inr).ncard := by
    have hset : e '' (S ∩ Set.range Sum.inr) = e '' S ∩ Set.range Sum.inl := by
      ext v
      constructor
      · rintro ⟨w, ⟨hwS, y, rfl⟩, rfl⟩
        exact ⟨⟨Sum.inr y, hwS, rfl⟩, ⟨y, rfl⟩⟩
      · rintro ⟨⟨w, hwS, rfl⟩, ⟨y, hy⟩⟩
        cases w with
        | inl x => exact absurd hy (by simp [e, completeBipartiteGraphSymm])
        | inr y' => exact ⟨Sum.inr y', ⟨hwS, y', rfl⟩, rfl⟩
    rw [← hset, Set.ncard_image_of_injective _ e.injective]
  constructor
  · intro hS
    by_contra hnot
    push Not at hnot
    obtain ⟨hnotboth, hltX, hltY⟩ := hnot
    by_cases hX : ∃ x : Fin n, Sum.inl x ∈ S
    · exact not_isPowerDominatingSet_completeBipartiteGraph_of_inl_only S hX
        (fun y hy ↦ hnotboth hX y hy) hltX hS
    · by_cases hY : ∃ y : Fin m, Sum.inr y ∈ S
      · have hS' : (completeBipartiteGraph (Fin m) (Fin n)).IsPowerDominatingSet (e '' S) :=
          (e.isPowerDominatingSet_image_iff S).mpr hS
        have hY' : ∃ y : Fin m, Sum.inl y ∈ e '' S := by
          obtain ⟨y, hy⟩ := hY
          refine ⟨y, ?_⟩
          exact ⟨Sum.inr y, hy, rfl⟩
        have hX' : ∀ x : Fin n, Sum.inr x ∉ e '' S := by
          rintro x ⟨w, hw, h⟩
          cases w with
          | inl x' =>
            have : x' = x := by simpa [e, completeBipartiteGraphSymm] using h
            exact hX ⟨x', hw⟩
          | inr _ => simp [e, completeBipartiteGraphSymm] at h
        exact not_isPowerDominatingSet_completeBipartiteGraph_of_inl_only (e '' S) hY' hX'
          (himg_inr.symm ▸ hltY) hS'
      · have hSe : S = ∅ := by
          ext v; cases v with
          | inl x => simp [show Sum.inl x ∉ S from fun hx ↦ hX ⟨x, hx⟩]
          | inr y => simp [show Sum.inr y ∉ S from fun hy ↦ hY ⟨y, hy⟩]
        rw [hSe, isPowerDominatingSet_empty_iff] at hS
        exact hS.false (Sum.inl ⟨0, by omega⟩)
  · rintro (⟨⟨x, hx⟩, ⟨y, hy⟩⟩ | hX | hY)
    · apply IsDominatingSet.isPowerDominatingSet
      rw [isDominatingSet_iff]
      intro v
      cases v with
      | inl _ => exact Or.inr ⟨Sum.inr y, hy, by simp [completeBipartiteGraph_adj]⟩
      | inr _ => exact Or.inr ⟨Sum.inl x, hx, by simp [completeBipartiteGraph_adj]⟩
    · exact isPowerDominatingSet_completeBipartiteGraph_of_inl_large hn hm hX
    · rw [← e.isPowerDominatingSet_image_iff S]
      exact isPowerDominatingSet_completeBipartiteGraph_of_inl_large hm hn (himg_inr.symm ▸ hY)

/-- For `n, m ≥ 3`, the complete bipartite graph `K_{n,m}` has power domination number `2`. -/
theorem powerDomNumber_completeBipartiteGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (completeBipartiteGraph (Fin n) (Fin m)).powerDomNumber = 2 := by
  apply le_antisymm
  · have hS : (completeBipartiteGraph (Fin n) (Fin m)).IsPowerDominatingSet
        {Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩} := by
      rw [isPowerDominatingSet_completeBipartiteGraph_iff (by omega) (by omega)]
      exact Or.inl ⟨⟨⟨0, by omega⟩, by simp⟩, ⟨⟨0, by omega⟩, by simp⟩⟩
    have hle :=
      (completeBipartiteGraph (Fin n) (Fin m)).powerDomNumber_le_of_isPowerDominatingSet hS
    have hcard :
        ({Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩} : Set (Fin n ⊕ Fin m)).ncard = 2 :=
      Set.ncard_pair (by simp)
    omega
  · rw [le_powerDomNumber_iff]
    intro S hS
    rw [isPowerDominatingSet_completeBipartiteGraph_iff (by omega) (by omega)] at hS
    rcases hS with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ | hX | hY
    · have hsub : ({Sum.inl x, Sum.inr y} : Set (Fin n ⊕ Fin m)) ⊆ S := by
        rintro _ (rfl | rfl) <;> assumption
      have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
      rwa [Set.ncard_pair (by simp)] at hle
    · have hle := Set.ncard_le_ncard (Set.inter_subset_left (s := S) (t := Set.range Sum.inl))
        (Set.toFinite S)
      omega
    · have hle := Set.ncard_le_ncard (Set.inter_subset_left (s := S) (t := Set.range Sum.inr))
        (Set.toFinite S)
      omega

/-! ### Spiders, spider covers, and Haynes–Hedetniemi–Hedetniemi–Henning (2002) -/

/-- A *spider* is a tree with at most one vertex of degree at least `3`. -/
def IsSpider (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ Set.Subsingleton {v : V | 3 ≤ (G.neighborSet v).encard}

lemma isSpider_def (G : SimpleGraph V) :
    G.IsSpider = (G.IsTree ∧ Set.Subsingleton {v : V | 3 ≤ (G.neighborSet v).encard}) := by rfl

lemma isSpider_iff (G : SimpleGraph V) :
    G.IsSpider ↔ G.IsTree ∧ Set.Subsingleton {v : V | 3 ≤ (G.neighborSet v).encard} := by rfl

/-- A *spider cover* of a graph `G` is a family `P` of pairwise disjoint subsets covering `V` such
that each induced subgraph `G[s]` (`s ∈ P`) is a spider. -/
def IsSpiderCover (G : SimpleGraph V) (P : Set (Set V)) : Prop :=
  P.PairwiseDisjoint id ∧ ⋃ s ∈ P, s = Set.univ ∧ ∀ s ∈ P, (G.induce s).IsSpider

lemma isSpiderCover_def (G : SimpleGraph V) (P : Set (Set V)) :
    G.IsSpiderCover P =
      (P.PairwiseDisjoint id ∧ ⋃ s ∈ P, s = Set.univ ∧ ∀ s ∈ P, (G.induce s).IsSpider) := by rfl

lemma isSpiderCover_iff (G : SimpleGraph V) (P : Set (Set V)) :
    G.IsSpiderCover P ↔
      P.PairwiseDisjoint id ∧ ⋃ s ∈ P, s = Set.univ ∧ ∀ s ∈ P, (G.induce s).IsSpider := by rfl

/-- The *spider number* `sp(G)` of a graph `G` is the minimum number of parts in a spider cover
of `G`. -/
noncomputable def spiderNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ P : Set (Set V), G.IsSpiderCover P ∧ P.ncard = k}

lemma spiderNumber_def (G : SimpleGraph V) :
    G.spiderNumber = sInf {k : ℕ | ∃ P : Set (Set V), G.IsSpiderCover P ∧ P.ncard = k} := by rfl

/-- The singleton partition `{{v} | v ∈ V}` is always a spider cover. -/
@[simp]
theorem isSpiderCover_singletons (G : SimpleGraph V) :
    G.IsSpiderCover (Set.range fun v : V ↦ ({v} : Set V)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
    change Disjoint ({u} : Set V) ({v} : Set V)
    rw [Set.disjoint_singleton]
    intro huv
    exact hne (by subst huv; rfl)
  · ext v
    simp
  · rintro _ ⟨v, rfl⟩
    have hsub : ∀ x y : ({v} : Set V), x = y := fun x y ↦
      Subtype.ext ((Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm)
    have hconn : (G.induce {v}).Connected :=
      @Connected.mk _ _ (fun x y ↦ by rw [hsub x y]) ⟨⟨v, rfl⟩⟩
    refine ⟨⟨hconn, fun x c hc ↦ ?_⟩, fun x _ y _ ↦ hsub x y⟩
    have hlen : 0 < c.length := hc.three_le_length.trans_lt' (by decide)
    cases c with
    | nil => simp at hlen
    | cons hadj _ => exact (G.induce {v}).ne_of_adj hadj (hsub _ _)

/-- Every graph admits a spider cover realizing its spider number. -/
theorem exists_isSpiderCover_ncard_eq (G : SimpleGraph V) :
    ∃ P : Set (Set V), G.IsSpiderCover P ∧ P.ncard = G.spiderNumber := by
  rw [spiderNumber_def]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ P : Set (Set V), G.IsSpiderCover P ∧ P.ncard = k})
    ⟨_, _, isSpiderCover_singletons G, rfl⟩

lemma spiderNumber_le_of_isSpiderCover {G : SimpleGraph V} {P : Set (Set V)}
    (hP : G.IsSpiderCover P) : G.spiderNumber ≤ P.ncard := by
  rw [spiderNumber_def]
  exact Nat.sInf_le ⟨P, hP, rfl⟩

lemma le_spiderNumber_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.spiderNumber ↔ ∀ P : Set (Set V), G.IsSpiderCover P → k ≤ P.ncard := by
  constructor
  · intro hk P hP
    exact hk.trans (G.spiderNumber_le_of_isSpiderCover hP)
  · intro h
    obtain ⟨P, hP, hcard⟩ := G.exists_isSpiderCover_ncard_eq
    rw [← hcard]
    exact h P hP

private lemma spiderCover_part_nonempty {G : SimpleGraph V} {P : Set (Set V)}
    (hP : G.IsSpiderCover P) {s : Set V} (hs : s ∈ P) : s.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := (hP.2.2 s hs).1.connected.nonempty
  exact ⟨v, hv⟩

/-- Helper: given a spider cover `P` with chosen centers `f : P → V` and `B = P(range f)`, any part
meeting `Bᶜ` sends a bridge edge from `B` to `Bᶜ` into a different part. -/
private lemma exists_bridge_of_spiderCover [Finite V] {G : SimpleGraph V} {P : Set (Set V)}
    (hP : G.IsSpiderCover P) (f : P → V) (hf_mem : ∀ s : P, f s ∈ s.1)
    (hf_deg : ∀ s : P, ∀ x : s.1, x.1 ≠ f s → ((G.induce s.1).neighborSet x).encard ≤ 2)
    (part : V → P) (hpart_mem : ∀ v : V, v ∈ (part v).1) :
    let B := G.zeroForcingClosure (G.setClosedNeighborSet (Set.range f))
    ∀ s : P, (s.1 \ B).Nonempty →
      ∃ w y : V, w ∈ s.1 ∧ w ∈ B ∧ y ∉ B ∧ G.Adj w y ∧ part y ≠ s := by
  classical
  intro B s ⟨u, hus, huB⟩
  have hBclosed : G.zeroForcingStep B = B := G.zeroForcingStep_zeroForcingClosure _
  have hSsubB : G.setClosedNeighborSet (Set.range f) ⊆ B := G.subset_zeroForcingClosure _
  have hsp := hP.2.2 s.1 s.2
  have hcsB : f s ∈ B := hSsubB ((mem_setClosedNeighborSet G _ _).mpr (Or.inl ⟨s, rfl⟩))
  let p := hsp.1.uniquePath ⟨f s, hf_mem s⟩ ⟨u, hus⟩
  let bad : Finset (Fin p.support.length) :=
    Finset.univ.filter (fun j ↦ (p.support[j.1] : V) ∉ B)
  have hbad_ne : bad.Nonempty := by
    refine ⟨⟨p.support.length - 1, by simp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hlast := Walk.getLast_support p
    rw [List.getLast_eq_getElem] at hlast
    simpa [hlast] using huB
  let j := bad.min' hbad_ne
  have hj_notB : (p.support[j.1] : V) ∉ B := (Finset.mem_filter.mp (bad.min'_mem hbad_ne)).2
  have hj_pos : 0 < j.1 := by
    by_contra h0
    have hj0 : j.1 = 0 := by omega
    have hhead : p.support[0] = ⟨f s, hf_mem s⟩ := by simp [p]
    have h0eq : (p.support[j.1] : V) = f s := by
      have : p.support[j.1] = p.support[0] := by congr 1
      rw [this, hhead]
    exact hj_notB (h0eq.symm ▸ hcsB)
  have hprevB : ∀ i : ℕ, (hi : i < j.1) → (p.support[i]'(by omega) : V) ∈ B := by
    intro i hi
    by_contra hnot
    have hmem : (⟨i, by omega⟩ : Fin p.support.length) ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    have hle : j ≤ ⟨i, by omega⟩ := bad.min'_le _ hmem
    change j.1 ≤ i at hle
    omega
  set w_sub : s.1 := p.support[j.1 - 1]'(by omega)
  set z_sub : s.1 := p.support[j.1]
  have hwB : w_sub.1 ∈ B := hprevB (j.1 - 1) (by omega)
  have hwz_ind : (G.induce s.1).Adj w_sub z_sub := by
    have h := List.isChain_iff_getElem.mp p.isChain_adj_support (j.1 - 1) (by omega)
    simpa [w_sub, z_sub, Nat.sub_add_cancel hj_pos] using h
  have hw_ne_c : w_sub.1 ≠ f s := by
    intro hwc
    exact hj_notB (hSsubB ((mem_setClosedNeighborSet G _ z_sub.1).mpr
      (Or.inr ⟨f s, ⟨s, rfl⟩, hwc ▸ hwz_ind⟩)))
  have hj_ge2 : 2 ≤ j.1 := by
    by_contra hlt2
    have hj1 : j.1 = 1 := by omega
    have hhead : p.support[0] = ⟨f s, hf_mem s⟩ := by simp [p]
    have h0eq : w_sub = ⟨f s, hf_mem s⟩ := by
      have : w_sub = p.support[0] := by simp [w_sub, hj1]
      exact this.trans hhead
    exact hw_ne_c (congrArg Subtype.val h0eq)
  set a_sub : s.1 := p.support[j.1 - 2]'(by omega)
  have haB : a_sub.1 ∈ B := hprevB (j.1 - 2) (by omega)
  have haw_ind : (G.induce s.1).Adj a_sub w_sub := by
    have h := List.isChain_iff_getElem.mp p.isChain_adj_support (j.1 - 2) (by omega)
    have hidx : j.1 - 2 + 1 = j.1 - 1 := by omega
    simpa [a_sub, w_sub, hidx] using h
  have haz_ne : a_sub ≠ z_sub := by
    have hnd := (hsp.1.uniquePath_isPath ⟨f s, hf_mem s⟩ ⟨u, hus⟩).support_nodup
    intro heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  have hy_ex : ∃ y : V, G.Adj w_sub.1 y ∧ y ∉ B ∧ y ≠ z_sub.1 := by
    by_contra hno
    push Not at hno
    have hzf : G.ZeroForces B w_sub.1 z_sub.1 :=
      (zeroForces_iff G B w_sub.1 z_sub.1).mpr
        ⟨hwB, hj_notB, hwz_ind, fun y hwy hyB ↦ hno y hwy hyB⟩
    have hzB : z_sub.1 ∈ G.zeroForcingStep B :=
      (mem_zeroForcingStep G B _).mpr (Or.inr ⟨w_sub.1, hzf⟩)
    rw [hBclosed] at hzB
    exact hj_notB hzB
  obtain ⟨y, hwy, hyB, hyz⟩ := hy_ex
  have hy_not_s : y ∉ s.1 := by
    intro hys
    have hya : (⟨y, hys⟩ : s.1) ≠ a_sub := fun h ↦ by
      have hy_eq : y = a_sub.1 := congrArg Subtype.val h
      exact hyB (hy_eq ▸ haB)
    have hyz' : (⟨y, hys⟩ : s.1) ≠ z_sub := fun h ↦ hyz (congrArg Subtype.val h)
    have hsub3 : ({a_sub, z_sub, ⟨y, hys⟩} : Set s.1) ⊆ (G.induce s.1).neighborSet w_sub := by
      intro q hq
      rcases hq with rfl | rfl | rfl
      · exact haw_ind.symm
      · exact hwz_ind
      · exact hwy
    have hcard3 : ({a_sub, z_sub, ⟨y, hys⟩} : Set s.1).encard = 3 := by
      rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_singleton]
      · norm_num
      · exact fun h ↦ hyz' (Set.mem_singleton_iff.mp h).symm
      · simp [haz_ne, Ne.symm hya]
    have hle := Set.encard_le_encard hsub3
    rw [hcard3] at hle
    exact absurd (hle.trans (hf_deg s w_sub hw_ne_c)) (by decide)
  exact ⟨w_sub.1, y, w_sub.2, hwB, hyB, hwy, fun h ↦ hy_not_s (h ▸ hpart_mem y)⟩

/-- Helper: in a finite tree, `G.powerDomNumber ≤ G.spiderNumber`. -/
private theorem powerDomNumber_le_spiderNumber_of_isTree [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) : G.powerDomNumber ≤ G.spiderNumber := by
  classical
  obtain ⟨P, hP, hPcard⟩ := G.exists_isSpiderCover_ncard_eq
  have hcenter : ∀ s : P, ∃ c : V, c ∈ s.1 ∧
      ∀ x : s.1, x.1 ≠ c → ((G.induce s.1).neighborSet x).encard ≤ 2 := by
    intro ⟨s, hs⟩
    have hsp := hP.2.2 s hs
    by_cases hex : ∃ c : s, 3 ≤ ((G.induce s).neighborSet c).encard
    · obtain ⟨⟨c, hc⟩, hc3⟩ := hex
      refine ⟨c, hc, fun x hne ↦ ?_⟩
      by_contra hgt
      have hge3 : 3 ≤ ((G.induce s).neighborSet x).encard := Order.add_one_le_of_lt (not_le.mp hgt)
      exact hne (congrArg Subtype.val (hsp.2 hge3 hc3))
    · push Not at hex
      obtain ⟨c, hc⟩ := spiderCover_part_nonempty hP hs
      exact ⟨c, hc, fun x _ ↦ Order.le_of_lt_add_one (hex x)⟩
  choose f hf_mem hf_deg using hcenter
  let S : Set V := Set.range f
  have hS_card : S.ncard ≤ P.ncard := by
    change (Set.range f).ncard ≤ P.ncard
    have h1 : (Set.range f).ncard ≤ (Set.univ : Set P).ncard := by
      rw [← Set.image_univ]; exact Set.ncard_image_le (Set.toFinite _)
    have h2 : (Set.univ : Set P).ncard = P.ncard := by rw [Set.ncard_univ, Nat.card_coe_set_eq]
    omega
  suffices hSpds : G.IsPowerDominatingSet S by
    have hle := G.powerDomNumber_le_of_isPowerDominatingSet hSpds
    omega
  set B := G.zeroForcingClosure (G.setClosedNeighborSet S)
  rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff]
  by_contra hne_univ
  have hpart_ex : ∀ v : V, ∃ s : P, v ∈ s.1 := by
    intro v
    have hv : v ∈ ⋃ s ∈ P, s := by rw [hP.2.1]; trivial
    rw [Set.mem_iUnion₂] at hv
    obtain ⟨s, hs, hvs⟩ := hv
    exact ⟨⟨s, hs⟩, hvs⟩
  choose part hpart_mem using hpart_ex
  have hpart_eq : ∀ {v : V} {s : P}, v ∈ s.1 → part v = s := by
    intro v s hvs
    by_contra hne
    have hdisj := hP.1 (part v).2 s.2 (fun h ↦ hne (Subtype.ext h))
    exact Set.disjoint_left.mp hdisj (hpart_mem v) hvs
  let Q : Set P := {s : P | (s.1 \ B).Nonempty}
  have hQ_ne : Q.Nonempty := by
    have hex : ∃ v : V, v ∉ B := by
      by_contra hall; push Not at hall
      exact hne_univ (Set.eq_univ_of_forall hall)
    obtain ⟨v, hvB⟩ := hex
    exact ⟨part v, v, hpart_mem v, hvB⟩
  have hnext : ∀ s : Q, ∃ t : Q, ∃ w y : V,
      w ∈ s.1.1 ∧ w ∈ B ∧ y ∈ t.1.1 ∧ y ∉ B ∧ G.Adj w y ∧ t ≠ s := by
    intro ⟨s, hs⟩
    obtain ⟨w, y, hws, hwB, hyB, hwy, hpy_ne⟩ :=
      exists_bridge_of_spiderCover hP f hf_mem hf_deg part hpart_mem s hs
    exact ⟨⟨part y, y, hpart_mem y, hyB⟩, w, y, hws, hwB, hpart_mem y, hyB, hwy,
      fun h ↦ hpy_ne (congrArg Subtype.val h)⟩
  choose nxt nw ny hnw_mem hnw_B hny_mem hny_nB h_adj hnxt_ne using hnext
  obtain ⟨q₀⟩ := hQ_ne.to_subtype
  have : Finite Q := Set.finite_coe_iff.mpr (Set.toFinite Q)
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ nxt^[n] q₀)
  have hex_per : ∃ d : ℕ, 1 ≤ d ∧ ∃ x : Q, nxt^[d] x = x := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b - a, by omega, nxt^[a] q₀, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact heq.symm
    · refine ⟨a - b, by omega, nxt^[b] q₀, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt)]; exact heq
  set m := Nat.find hex_per with hm_def
  obtain ⟨hm1, x₀, hx₀⟩ := Nat.find_spec hex_per
  rw [← hm_def] at hm1 hx₀
  have hm2 : 2 ≤ m := by
    have hne1 : m ≠ 1 := fun hm1' ↦ by
      rw [hm1', Function.iterate_one] at hx₀
      exact hnxt_ne x₀ hx₀
    omega
  let c : ℕ → Q := fun i ↦ nxt^[i] x₀
  have hc_step : ∀ i : ℕ, c (i + 1) = nxt (c i) := fun i ↦ Function.iterate_succ_apply' nxt i x₀
  have hc_inj : ∀ i j : ℕ, i < m → j < m → i ≠ j → c i ≠ c j := by
    intro i j hi hj hij heq_ij
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi hij.symm heq_ij.symm (by omega)
    have hfix : nxt^[j - i] (c i) = c i := by
      dsimp only [c]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
      exact heq_ij.symm
    exact Nat.find_min hex_per (by omega : j - i < m) ⟨by omega, c i, hfix⟩
  let e₀ : Sym2 V := s(nw (c 0), ny (c 0))
  have hbridge_ne : ∀ i : ℕ, 0 < i → i < m → s(nw (c i), ny (c i)) ≠ e₀ := by
    intro i hi him heq_e
    rw [Sym2.eq_iff] at heq_e
    rcases heq_e with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hdisj := hP.1 (c i).1.2 (c 0).1.2
        (fun h ↦ hc_inj i 0 him (by omega) (by omega) (Subtype.ext (Subtype.ext h)))
      exact Set.disjoint_left.mp hdisj (hnw_mem (c i)) (h1 ▸ hnw_mem (c 0))
    · exact hny_nB (c 0) (h1 ▸ hnw_B (c i))
  have hwalk_in_part : ∀ (s : P) (u v : V), u ∈ s.1 → v ∈ s.1 →
      ∃ q : G.Walk u v, e₀ ∉ q.edges := by
    intro s u v hu hv
    obtain ⟨q_ind⟩ := (hP.2.2 s.1 s.2).1.connected ⟨u, hu⟩ ⟨v, hv⟩
    let q_map : G.Walk ((Embedding.induce s.1).toHom ⟨u, hu⟩)
        ((Embedding.induce s.1).toHom ⟨v, hv⟩) := q_ind.map (Embedding.induce s.1).toHom
    refine ⟨q_map, ?_⟩
    intro he0
    have he0' : e₀ ∈ q_map.edges := he0
    rw [Walk.edges_map, List.mem_map] at he0'
    obtain ⟨e, _, he⟩ := he0'
    induction e using Sym2.ind with
    | _ a b =>
      change s(a.1, b.1) = s(nw (c 0), ny (c 0)) at he
      have hmem1 : ny (c 0) ∈ (c 1).1.1 := by rw [hc_step 0]; exact hny_mem (c 0)
      rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h0 : s = (c 0).1 := (hpart_eq (h1 ▸ a.2)).symm.trans (hpart_eq (hnw_mem (c 0)))
        have h1' : s = (c 1).1 := (hpart_eq (h2 ▸ b.2)).symm.trans (hpart_eq hmem1)
        exact hc_inj 0 1 (by omega) (by omega) (by omega) (Subtype.ext (h0.symm.trans h1'))
      · have h0 : s = (c 0).1 := (hpart_eq (h2 ▸ b.2)).symm.trans (hpart_eq (hnw_mem (c 0)))
        have h1' : s = (c 1).1 := (hpart_eq (h1 ▸ a.2)).symm.trans (hpart_eq hmem1)
        exact hc_inj 0 1 (by omega) (by omega) (by omega) (Subtype.ext (h0.symm.trans h1'))
  have hwalk_k : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ∃ q : G.Walk (ny (c 0)) (nw (c k)), e₀ ∉ q.edges := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hmem1 : ny (c 0) ∈ (c 1).1.1 := by rw [hc_step 0]; exact hny_mem (c 0)
        exact hwalk_in_part (c 1).1 _ _ hmem1 (hnw_mem (c 1))
      · obtain ⟨q₁, hq₁⟩ := ih (by omega) (by omega)
        have hmem_nxt : ny (c k) ∈ (c (k + 1)).1.1 := by rw [hc_step k]; exact hny_mem (c k)
        obtain ⟨q₂, hq₂⟩ := hwalk_in_part (c (k + 1)).1 _ _ hmem_nxt (hnw_mem (c (k + 1)))
        refine ⟨q₁.append (.cons (h_adj (c k)) q₂), ?_⟩
        rw [Walk.edges_append, List.mem_append, Walk.edges_cons, List.mem_cons]
        rintro (h | h | h)
        · exact hq₁ h
        · exact hbridge_ne k (by omega) (by omega) h.symm
        · exact hq₂ h
  obtain ⟨q_back, hq_back⟩ := hwalk_k m (by omega) le_rfl
  have hend : nw (c m) = nw (c 0) := by
    have hcm : c m = c 0 := hx₀
    rw [hcm]
  let q_back' : G.Walk (ny (c 0)) (nw (c 0)) := q_back.copy rfl hend
  have hq_back' : e₀ ∉ q_back'.edges := by rw [Walk.edges_copy]; exact hq_back
  let r := q_back'.toPath
  have hr_e0 : e₀ ∉ r.1.edges := fun h ↦ hq_back' (Walk.edges_toPath_subset_edges q_back' h)
  have hcyc : (Walk.cons (h_adj (c 0)) r.1).IsCycle :=
    (Walk.cons_isCycle_iff r.1 (h_adj (c 0))).mpr ⟨r.2, hr_e0⟩
  exact hT.isAcyclic _ hcyc

/-- Helper: given a forcing-parent function `par` with strictly decreasing rank `rk` outside `S`
that is injective off `S`, the fibers of the resulting root-owner map form a spider cover of size
at most `S.ncard`. -/
private lemma spiderNumber_le_of_forcing_parent [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) {S : Set V} (rk : V → ℕ) (par : V → V)
    (hpar_adj : ∀ v ∉ S, G.Adj (par v) v)
    (hrk_par_lt : ∀ v ∉ S, rk (par v) < rk v)
    (hpar_inj : ∀ {v₁ v₂ : V}, v₁ ∉ S → v₂ ∉ S → par v₁ ∉ S → par v₁ = par v₂ → v₁ = v₂) :
    G.spiderNumber ≤ S.ncard := by
  classical
  let owner : V → V := WellFounded.fix (measure rk).wf fun v rec ↦
    if hvS : v ∈ S then v else rec (par v) (hrk_par_lt v hvS)
  have howner_mem : ∀ {v : V}, v ∈ S → owner v = v := fun hvS ↦ by
    dsimp only [owner]; rw [WellFounded.fix_eq, dite_eq_left hvS]
  have howner_notMem : ∀ {v : V}, v ∉ S → owner v = owner (par v) := fun hvS ↦ by
    dsimp only [owner]; rw [WellFounded.fix_eq, dite_eq_right hvS]
  have howner_in_S : ∀ v : V, owner v ∈ S := by
    intro v
    induction h : rk v using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases hvS : v ∈ S
      · rw [howner_mem hvS]; exact hvS
      · rw [howner_notMem hvS]; exact ih (rk (par v)) (h ▸ hrk_par_lt v hvS) (par v) rfl
  let F : V → Set V := fun s ↦ {v : V | owner v = s}
  let P : Set (Set V) := F '' S
  suffices hP : G.IsSpiderCover P from
    (G.spiderNumber_le_of_isSpiderCover hP).trans (Set.ncard_image_le (Set.toFinite S))
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨s₁, _, rfl⟩ _ ⟨s₂, _, rfl⟩ hne
    change Disjoint (F s₁) (F s₂)
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    have heq : s₁ = s₂ := hv₁.symm.trans hv₂
    exact hne (by subst heq; rfl)
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P, F, Set.mem_image]
    exact ⟨F (owner v), ⟨owner v, howner_in_S v, rfl⟩, rfl⟩
  · rintro _ ⟨s, hsS, rfl⟩
    let s₀ : F s := ⟨s, howner_mem hsS⟩
    have hpar_path : ∀ v : V, (hv : v ∈ F s) →
        ∃ p : (G.induce (F s)).Walk ⟨v, hv⟩ s₀,
          p.IsPath ∧
          (∀ hvS : v ∉ S, ∃ hpar : par v ∈ F s, ⟨par v, hpar⟩ ∈ p.support) ∧
          (∀ u ∈ p.support, rk u.1 ≤ rk v) := by
      intro v
      induction h : rk v using Nat.strong_induction_on generalizing v with
      | ind n ih =>
        intro hv
        by_cases hvS : v ∈ S
        · have hvs : v = s := (howner_mem hvS).symm.trans hv
          subst hvs
          refine ⟨Walk.nil, Walk.IsPath.nil, fun hne ↦ absurd hvS hne, ?_⟩
          intro u hu
          simp only [Walk.support_nil, List.mem_singleton] at hu
          rw [hu, h]
        · have hpar_in : par v ∈ F s := by
            change owner (par v) = s; rw [← howner_notMem hvS]; exact hv
          have hlt : rk (par v) < rk v := hrk_par_lt v hvS
          obtain ⟨p', hp'_path, _, hp'_rk⟩ := ih (rk (par v)) (h ▸ hlt) (par v) rfl hpar_in
          have hadj_ind : (G.induce (F s)).Adj ⟨v, hv⟩ ⟨par v, hpar_in⟩ := (hpar_adj v hvS).symm
          refine ⟨Walk.cons hadj_ind p', ?_, fun _ ↦ ⟨hpar_in, ?_⟩, ?_⟩
          · rw [Walk.cons_isPath_iff]
            exact ⟨hp'_path, fun hmem ↦ by have := hp'_rk ⟨v, hv⟩ hmem; dsimp at this; omega⟩
          · rw [Walk.support_cons]
            exact List.mem_cons_of_mem _ (Walk.start_mem_support p')
          · intro u hu
            rw [Walk.support_cons, List.mem_cons] at hu
            rcases hu with rfl | hu'
            · simp [h]
            · exact (hp'_rk u hu').trans (le_of_lt (h ▸ hlt))
    have hconn_s : (G.induce (F s)).Connected :=
      @Connected.mk _ _ (fun x y ↦
        let ⟨px, _, _, _⟩ := hpar_path x.1 x.2
        let ⟨py, _, _, _⟩ := hpar_path y.1 y.2
        px.reachable.trans py.reachable.symm) ⟨s₀⟩
    have htree_s : (G.induce (F s)).IsTree :=
      ⟨hconn_s, fun x c hc ↦
        hT.isAcyclic _ (hc.map (f := (Embedding.induce (G := G) (F s)).toHom)
          (Embedding.induce (G := G) (F s)).injective)⟩
    refine ⟨htree_s, ?_⟩
    have hpar_eq_tp : ∀ v : F s, v ≠ s₀ → (htree_s.treeParent s₀ v).1 = par v.1 := by
      intro v hvne
      have hvS : v.1 ∉ S := fun h ↦ hvne (Subtype.ext ((howner_mem h).symm.trans v.2))
      obtain ⟨p, hp_path, hp_mem, _⟩ := hpar_path v.1 v.2
      obtain ⟨hpar_in, hmem_supp⟩ := hp_mem hvS
      have hchild : htree_s.IsChild s₀ ⟨par v.1, hpar_in⟩ v := by
        rw [htree_s.isChild_def]
        refine ⟨hpar_adj v.1 hvS, ?_⟩
        rw [htree_s.isAncestor_def]
        have huniq := htree_s.uniquePath_eq_of_isPath hp_path.reverse
        rw [← huniq, Walk.support_reverse, List.mem_reverse]
        exact hmem_supp
      exact congrArg Subtype.val (htree_s.isAncestor_treeParent_of_isChild hchild)
    have hdeg_le2 : ∀ x : F s, x ≠ s₀ → ((G.induce (F s)).neighborSet x).encard ≤ 2 := by
      intro x hxne
      have hxS : x.1 ∉ S := fun h ↦ hxne (Subtype.ext ((howner_mem h).symm.trans x.2))
      set p_x : F s := htree_s.treeParent s₀ x
      by_cases hch : ∃ y : F s, htree_s.IsChild s₀ x y
      · obtain ⟨y₀, hy₀⟩ := hch
        have hsub : (G.induce (F s)).neighborSet x ⊆ {p_x, y₀} := by
          intro y hy
          rw [mem_neighborSet, htree_s.adj_iff_isChild_or_isChild (o := s₀)] at hy
          rcases hy with hxy | hyx
          · right
            have hyS : y.1 ∉ S :=
              fun h ↦ hxy.ne_root (Subtype.ext ((howner_mem h).symm.trans y.2))
            have hy₀S : y₀.1 ∉ S :=
              fun h ↦ hy₀.ne_root (Subtype.ext ((howner_mem h).symm.trans y₀.2))
            have hpy : par y.1 = x.1 :=
              (hpar_eq_tp y hxy.ne_root).symm.trans
                (congrArg Subtype.val (htree_s.isAncestor_treeParent_of_isChild hxy))
            have hpy₀ : par y₀.1 = x.1 :=
              (hpar_eq_tp y₀ hy₀.ne_root).symm.trans
                (congrArg Subtype.val (htree_s.isAncestor_treeParent_of_isChild hy₀))
            exact Subtype.ext (hpar_inj hyS hy₀S (hpy ▸ hxS) (hpy.trans hpy₀.symm))
          · left; exact (htree_s.isAncestor_treeParent_of_isChild hyx).symm
        calc ((G.induce (F s)).neighborSet x).encard
            ≤ ({p_x, y₀} : Set (F s)).encard := Set.encard_le_encard hsub
          _ ≤ ({y₀} : Set (F s)).encard + 1 := Set.encard_insert_le p_x (s := {y₀})
          _ = 2 := by simp [Set.encard_singleton]; norm_num
      · push Not at hch
        have hsub : (G.induce (F s)).neighborSet x ⊆ {p_x} := by
          intro y hy
          rw [mem_neighborSet, htree_s.adj_iff_isChild_or_isChild (o := s₀)] at hy
          rcases hy with hxy | hyx
          · exact absurd hxy (hch y)
          · exact (htree_s.isAncestor_treeParent_of_isChild hyx).symm
        exact (Set.encard_le_encard hsub).trans (by simp)
    intro x hx y hy
    have hxeq : x = s₀ := by
      by_contra hne; exact absurd (hx.trans (hdeg_le2 x hne)) (by decide)
    have hyeq : y = s₀ := by
      by_contra hne; exact absurd (hy.trans (hdeg_le2 y hne)) (by decide)
    exact hxeq.trans hyeq.symm

/-- Helper: in a finite tree, `G.spiderNumber ≤ G.powerDomNumber`. -/
private theorem spiderNumber_le_powerDomNumber_of_isTree [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) : G.spiderNumber ≤ G.powerDomNumber := by
  classical
  obtain ⟨S, hS, hScard⟩ := G.exists_isPowerDominatingSet_ncard_eq
  rw [← hScard]
  obtain ⟨L, hL, hLnodup, hLdisj, hLuniv, _⟩ :=
    G.exists_isForcingSeq_of_isZeroForcingSet
      ((isPowerDominatingSet_iff_isZeroForcingSet G S).mp hS)
  have hL_fst_nodup : (L.map Prod.fst).Nodup := hL.isZGrundySeq_map_fst.nodup
  have hmem_ex : ∀ v : V, v ∈ S ∨ (v ∈ G.setClosedNeighborSet S ∧ v ∉ S) ∨
      ∃ i : Fin L.length, L[i].2 = v := by
    intro v
    by_cases hvS : v ∈ S
    · exact Or.inl hvS
    · by_cases hvB : v ∈ G.setClosedNeighborSet S
      · exact Or.inr (Or.inl ⟨hvB, hvS⟩)
      · right; right
        have hvU : v ∈ G.setClosedNeighborSet S ∪ {x | x ∈ L.map Prod.snd} := by
          rw [hLuniv]; trivial
        rcases hvU with h | h
        · exact absurd h hvB
        · simp only [Set.mem_ofPred_eq, List.mem_map] at h
          obtain ⟨e, hmem, rfl⟩ := h
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
          exact ⟨⟨i, hi⟩, congrArg Prod.snd heq⟩
  have hi_uniq : ∀ {i j : Fin L.length}, L[i].2 = L[j].2 → i = j := by
    intro i j hij
    have h1 : (L.map Prod.snd)[i.1]'(by simp) = (L.map Prod.snd)[j.1]'(by simp) := by
      simpa using hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hLnodup).mp h1)
  have hdom_pick : ∀ v : V, v ∈ G.setClosedNeighborSet S → v ∉ S → ∃ s ∈ S, G.Adj s v :=
    fun v hvB hvS ↦ ((mem_setClosedNeighborSet G S v).mp hvB).resolve_left hvS
  let rk : V → ℕ := fun v ↦
    if v ∈ S then 0
    else if v ∈ G.setClosedNeighborSet S then 1
    else if h : ∃ i : Fin L.length, L[i].2 = v then h.choose.1 + 2 else 0
  let par : V → V := fun v ↦
    if hvS : v ∈ S then v
    else if hvB : v ∈ G.setClosedNeighborSet S then (hdom_pick v hvB hvS).choose
    else if h : ∃ i : Fin L.length, L[i].2 = v then L[h.choose].1 else v
  refine spiderNumber_le_of_forcing_parent hT rk par ?_ ?_ ?_
  · intro v hvS
    simp only [par, dite_eq_right hvS]
    split_ifs with hvB hL'
    · exact (hdom_pick v hvB hvS).choose_spec.2
    · have hzf := (isForcingSeq_iff G _ L).mp hL hL'.choose
      have hadj := ((zeroForces_iff _ _ _ _).mp hzf).2.2.1
      rwa [hL'.choose_spec] at hadj
    · rcases hmem_ex v with h | ⟨h, _⟩ | h
      · exact absurd h hvS
      · exact absurd h hvB
      · exact absurd h hL'
  · intro v hvS
    by_cases hvB : v ∈ G.setClosedNeighborSet S
    · have hpS : par v ∈ S := by
        simp only [par, dite_eq_right hvS, dite_eq_left hvB]
        exact (hdom_pick v hvB hvS).choose_spec.1
      have h1 : rk (par v) = 0 := by simp only [rk, ite_eq_left hpS]
      have h2 : rk v = 1 := by simp only [rk, ite_eq_right hvS, ite_eq_left hvB]
      omega
    · have hL' : ∃ i : Fin L.length, L[i].2 = v :=
        (hmem_ex v).resolve_left hvS |>.resolve_left (fun h ↦ hvB h.1)
      set i := hL'.choose
      have hp_eq : par v = L[i].1 := by
        simp only [par, dite_eq_right hvS, dite_eq_right hvB, dite_eq_left hL', i]
      have hrk_v : rk v = i.1 + 2 := by
        simp only [rk, ite_eq_right hvS, ite_eq_right hvB, dite_eq_left hL', i]
      have hzf := (isForcingSeq_iff G _ L).mp hL i
      have hu_pre := (mem_forcingPrefix _ _ _ _).mp ((zeroForces_iff _ _ _ _).mp hzf).1
      rw [hp_eq, hrk_v]
      rcases hu_pre with huB | huL
      · by_cases huS : L[i].1 ∈ S
        · have : rk L[i].1 = 0 := by simp only [rk, ite_eq_left huS]
          omega
        · have : rk L[i].1 = 1 := by simp only [rk, ite_eq_right huS, ite_eq_left huB]
          omega
      · rw [List.mem_map] at huL
        obtain ⟨e, he_take, he_snd⟩ := huL
        obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem he_take
        have hj_lt : j < i.1 := by
          have := List.length_take (i := i.1) (l := L); omega
        have hLj : L[j]'(by omega) = e := by simpa [List.getElem_take] using hj_eq
        have hu_notB : L[i].1 ∉ G.setClosedNeighborSet S := by
          intro hB
          have hmem_snd : L[i].1 ∈ {x | x ∈ L.map Prod.snd} := by
            simp only [Set.mem_ofPred_eq, List.mem_map]
            exact ⟨e, List.mem_of_mem_take he_take, he_snd⟩
          exact Set.disjoint_left.mp hLdisj hB hmem_snd
        have hu_notS : L[i].1 ∉ S := fun hS' ↦
          hu_notB ((mem_setClosedNeighborSet G S _).mpr (Or.inl hS'))
        let jFin : Fin L.length := ⟨j, by omega⟩
        have hLj_snd : L[jFin].2 = L[i].1 := by
          change (L[j]'(by omega)).2 = L[i].1; rw [hLj, he_snd]
        have hu_ex : ∃ j' : Fin L.length, L[j'].2 = L[i].1 := ⟨jFin, hLj_snd⟩
        have hchoose_eq : hu_ex.choose = jFin := hi_uniq (hu_ex.choose_spec.trans hLj_snd.symm)
        have hrk_u : rk L[i].1 = j + 2 := by
          simp only [rk, ite_eq_right hu_notS, ite_eq_right hu_notB, dite_eq_left hu_ex,
            hchoose_eq, jFin]
        omega
  · intro v₁ v₂ hv₁ hv₂ hpS hpeq
    have hv₁B : v₁ ∉ G.setClosedNeighborSet S := by
      intro hB
      exact hpS (by simp only [par, dite_eq_right hv₁, dite_eq_left hB]
                    exact (hdom_pick v₁ hB hv₁).choose_spec.1)
    have hv₂B : v₂ ∉ G.setClosedNeighborSet S := by
      intro hB
      exact hpS (hpeq ▸ by simp only [par, dite_eq_right hv₂, dite_eq_left hB]
                           exact (hdom_pick v₂ hB hv₂).choose_spec.1)
    have h₁ : ∃ i : Fin L.length, L[i].2 = v₁ :=
      (hmem_ex v₁).resolve_left hv₁ |>.resolve_left (fun h ↦ hv₁B h.1)
    have h₂ : ∃ i : Fin L.length, L[i].2 = v₂ :=
      (hmem_ex v₂).resolve_left hv₂ |>.resolve_left (fun h ↦ hv₂B h.1)
    have hp1 : par v₁ = L[h₁.choose].1 := by
      simp only [par, dite_eq_right hv₁, dite_eq_right hv₁B, dite_eq_left h₁]
    have hp2 : par v₂ = L[h₂.choose].1 := by
      simp only [par, dite_eq_right hv₂, dite_eq_right hv₂B, dite_eq_left h₂]
    have hfst_eq : (L.map Prod.fst)[h₁.choose.1]'(by simp) =
        (L.map Prod.fst)[h₂.choose.1]'(by simp) := by
      simpa [hp1, hp2] using hpeq
    have hidx_eq : h₁.choose = h₂.choose :=
      Fin.ext ((List.Nodup.getElem_inj_iff hL_fst_nodup).mp hfst_eq)
    rw [← h₁.choose_spec, ← h₂.choose_spec, hidx_eq]

/-- **Haynes–Hedetniemi–Hedetniemi–Henning (2002, Theorem 12)**: for every finite tree `T`, the
power domination number equals the spider number, `γ_P(T) = sp(T)`. -/
theorem IsTree.powerDomNumber_eq_spiderNumber [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) : G.powerDomNumber = G.spiderNumber :=
  le_antisymm (powerDomNumber_le_spiderNumber_of_isTree hT)
    (spiderNumber_le_powerDomNumber_of_isTree hT)

end SimpleGraph

end
