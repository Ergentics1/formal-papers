module

public import PaperLib.Combinatorics.HereditaryGraph.BipartiteBiModule

import Mathlib.Data.Finset.Sort

/-!
# Chain-Block Bi-Module Lemma for Prime Bipartite Graphs

This file defines bipartite primeness (`PaperLib.SimpleGraph.IsBipartitePrime`) and proves the
abstract Chain-Block Partition Lemma for finite prime bipartite graphs together with three
corollaries extracting pairs of vertices sharing the minimum, maximum, or full neighborhood in a
target set.

## Main declarations

- `PaperLib.SimpleGraph.IsBipartitePrime`
- `PaperLib.SimpleGraph.IsBipartitePrime.symm`
- `PaperLib.SimpleGraph.IsBipartitePrime.bipartiteComplOn`
- `PaperLib.SimpleGraph.exists_minNbr_pair_of_order_law`
- `PaperLib.SimpleGraph.exists_maxNbr_pair_of_order_law`
- `PaperLib.SimpleGraph.exists_fullNbr_pair_of_order_law`
-/

public section

open scoped Finset

open SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*}

/-! ### 1. Primeness and the Abstract Chain-Block Lemma -/

section ChainBlock

/-- A bipartite graph `(G, A, B)` is **prime** if every proper bipartite bi-module contains at most
one vertex in `A` and at most one vertex in `B`. -/
def IsBipartitePrime (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ U : Set V, U ≠ Set.univ → G.IsBipartiteBiModule A B U →
    (A ∩ U).Subsingleton ∧ (B ∩ U).Subsingleton

lemma isBipartitePrime_iff (G : SimpleGraph V) (A B : Set V) :
    IsBipartitePrime G A B ↔
      (∀ U : Set V, U ≠ Set.univ → G.IsBipartiteBiModule A B U →
        (A ∩ U).Subsingleton ∧ (B ∩ U).Subsingleton) := by rfl

/-- On finite parts `A` and `B`, bipartite primeness is equivalent to the `Set.ncard` bound on
every proper bipartite bi-module. -/
lemma isBipartitePrime_iff_ncard {G : SimpleGraph V} {A B : Set V}
    (hA : A.Finite) (hB : B.Finite) :
    IsBipartitePrime G A B ↔
      (∀ U : Set V, U ≠ Set.univ → G.IsBipartiteBiModule A B U →
        (A ∩ U).ncard ≤ 1 ∧ (B ∩ U).ncard ≤ 1) := by
  refine forall₃_congr fun U _ _ ↦ and_congr ?_ ?_
  · have := (hA.inter_of_left U).to_subtype
    exact Set.ncard_le_one_iff_subsingleton.symm
  · have := (hB.inter_of_left U).to_subtype
    exact Set.ncard_le_one_iff_subsingleton.symm

/-- Primeness is symmetric in the two bipartition sides. -/
theorem IsBipartitePrime.symm {G : SimpleGraph V} {A B : Set V}
    (h : IsBipartitePrime G A B) : IsBipartitePrime G B A := fun U hU hmod ↦
  (h U hU hmod.symm).symm

/-- Primeness is preserved by bipartite complementation `bipartiteComplOn`. -/
theorem IsBipartitePrime.bipartiteComplOn {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (h : IsBipartitePrime G A B) :
    IsBipartitePrime (G.bipartiteComplOn A B) A B := fun U hU hmod ↦ by
  have hmod' := hmod.bipartiteComplOn hbip.1
  rw [bipartiteComplOn_bipartiteComplOn hbip] at hmod'
  exact h U hU hmod'

/-- In a prime finite bipartite graph, every proper `Finset` bi-module has at most one vertex
on each side. -/
lemma finset_card_le_one_of_isBipartitePrime [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V}
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    {U : Finset V} (hUne : ∃ v : V, v ∉ U)
    (hmod : G.IsBipartiteBiModule (A : Set V) (B : Set V) (U : Set V)) :
    #(A ∩ U) ≤ 1 ∧ #(B ∩ U) ≤ 1 := by
  obtain ⟨v, hv⟩ := hUne
  have hUne' : (U : Set V) ≠ Set.univ := fun h ↦ hv (by
    have : v ∈ (U : Set V) := by rw [h]; trivial
    exact Finset.mem_coe.mp this)
  have ⟨hA, hB⟩ := hprime (U : Set V) hUne' hmod
  rw [← Finset.coe_inter] at hA hB
  exact ⟨Finset.card_le_one.mpr hA, Finset.card_le_one.mpr hB⟩

/-- Constructor for `IsBipartiteBiModule` on `Finset` arguments. -/
lemma exists_finset_biModule_of_finset {G : SimpleGraph V}
    {A B U : Finset V}
    (hB : ∀ b ∈ B, b ∉ U → (∀ a ∈ A, a ∈ U → G.Adj a b) ∨ (∀ a ∈ A, a ∈ U → ¬ G.Adj a b))
    (hA : ∀ a ∈ A, a ∉ U → (∀ b ∈ B, b ∈ U → G.Adj a b) ∨ (∀ b ∈ B, b ∈ U → ¬ G.Adj a b)) :
    G.IsBipartiteBiModule (A : Set V) (B : Set V) (U : Set V) :=
  (isBipartiteBiModule_def G (A : Set V) (B : Set V) (U : Set V)).mpr
    ⟨fun b ⟨hbB, hbU⟩ ↦ (hB b hbB hbU).imp (fun h a ⟨haA, haU⟩ ↦ h a haA haU)
        (fun h a ⟨haA, haU⟩ ↦ h a haA haU),
     fun a ⟨haA, haU⟩ ↦ (hA a haA haU).imp (fun h b ⟨hbB, hbU⟩ ↦ h b hbB hbU)
        (fun h b ⟨hbB, hbU⟩ ↦ h b hbB hbU)⟩

private lemma mem_mergeSort_card {α : Type*} (L : List (Finset α))
    (s : Finset α) :
    s ∈ L.mergeSort (fun x y ↦ decide (#x ≤ #y)) ↔ s ∈ L :=
  (List.mergeSort_perm L _).mem_iff

private lemma nodup_mergeSort_card {α : Type*} {L : List (Finset α)}
    (hnd : L.Nodup) : (L.mergeSort (fun x y ↦ decide (#x ≤ #y))).Nodup :=
  (List.mergeSort_perm L _).nodup_iff.mpr hnd

private lemma pairwise_card_mergeSort {α : Type*} (L : List (Finset α)) :
    (L.mergeSort (fun x y ↦ decide (#x ≤ #y))).Pairwise (fun x y ↦ #x ≤ #y) := by
  have h := List.pairwise_mergeSort (le := fun x y : Finset α ↦ decide (#x ≤ #y))
    (fun a b c hab hbc ↦ decide_eq_true (Nat.le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc)))
    (fun a b ↦ by
      rcases Nat.le_total #a #b with h | h
      · simp [h]
      · simp [h]) L
  exact h.imp fun {x y} hxy ↦ of_decide_eq_true hxy

/-- Core chain-block decomposition on `Finset V`: orders distinct `R`-neighborhoods of `P` by
cardinality into a list `L` (`L.length ≥ 2`), showing every block `P_i` has size `1`, every
incremental layer `Q_i` and `Q_∞` has size `≤ 1`, and both `#Q_0 + #Q_1 ≤ 1` and
`#Q_{k-1} + #Q_∞ ≤ 1`. -/
private lemma chain_block_core [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B P Q R : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hPA : P ⊆ A) (hQB : Q ⊆ B) (hRB : R ⊆ B) (hQR : Disjoint Q R)
    (hUnifP : ∀ b ∈ B, b ∉ Q → b ∉ R → (∀ p ∈ P, G.Adj p b) ∨ (∀ p ∈ P, ¬ G.Adj p b))
    (hUnifQ : ∀ a ∈ A, a ∉ P → (∀ q ∈ Q, G.Adj a q) ∨ (∀ q ∈ Q, ¬ G.Adj a q))
    (hOrd : ∀ p₁ ∈ P, ∀ p₂ ∈ P, (∃ r ∈ R, G.Adj p₂ r ∧ ¬ G.Adj p₁ r) →
      ∀ q ∈ Q, G.Adj p₁ q → G.Adj p₂ q)
    (hMix : ∃ r ∈ R, (∃ p ∈ P, G.Adj p r) ∧ (∃ p ∈ P, ¬ G.Adj p r)) :
    ∃ (k : ℕ) (hk : 2 ≤ k) (p : Fin k → V) (Q_lay : Fin k → Finset V) (Q_inf : Finset V),
      Function.Injective p ∧
      (∀ i, p i ∈ P) ∧
      (∀ x ∈ P, ∃ i, x = p i) ∧
      (∀ i j, i < j → Q.filter (G.Adj (p i)) ⊆ Q.filter (G.Adj (p j))) ∧
      (∀ i, Q_lay i = Q.filter (G.Adj (p i)) \
        (Finset.univ.filter (fun r : Fin k ↦ r < i)).biUnion (fun r ↦ Q.filter (G.Adj (p r)))) ∧
      Q_inf = Q \ Q.filter (G.Adj (p ⟨k - 1, by omega⟩)) ∧
      (∀ i, #(Q_lay i) ≤ 1) ∧
      #Q_inf ≤ 1 ∧
      #(Q_lay ⟨0, by omega⟩) + #(Q_lay ⟨1, by omega⟩) ≤ 1 ∧
      #(Q_lay ⟨k - 1, by omega⟩) + #Q_inf ≤ 1 := by
  have hAB : Disjoint A B := Finset.disjoint_coe.mp hbip.1
  let nbrR : V → Finset V := fun x ↦ R.filter (G.Adj x)
  let nbrQ : V → Finset V := fun x ↦ Q.filter (G.Adj x)
  let S : Finset (Finset V) := P.image nbrR
  let L : List (Finset V) := S.toList.mergeSort (fun x y ↦ decide (#x ≤ #y))
  have hL_mem : ∀ s, s ∈ L ↔ s ∈ S := fun s ↦ by
    rw [mem_mergeSort_card, Finset.mem_toList]
  have hL_nd : L.Nodup := nodup_mergeSort_card (Finset.nodup_toList S)
  have hL_sorted : L.Pairwise (fun x y ↦ #x ≤ #y) := pairwise_card_mergeSort S.toList
  have hL_len2 : 2 ≤ L.length := by
    obtain ⟨r, hrR, ⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h2⟩⟩ := hMix
    have hne : nbrR p₁ ≠ nbrR p₂ := fun hEq ↦ by
      have : r ∈ nbrR p₁ := Finset.mem_filter.mpr ⟨hrR, h1⟩
      rw [hEq] at this
      exact h2 (Finset.mem_filter.mp this).2
    have hS2 : 2 ≤ #S := by
      have hsub : ({nbrR p₁, nbrR p₂} : Finset (Finset V)) ⊆ S := by
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact Finset.mem_image_of_mem nbrR hp₁
        · rw [Finset.mem_singleton.mp hs']; exact Finset.mem_image_of_mem nbrR hp₂
      exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
    have hlen : L.length = #S := by
      rw [(List.mergeSort_perm S.toList _).length_eq, Finset.length_toList]
    omega
  let k : ℕ := L.length
  let blk : Fin k → Finset V := fun i ↦ P.filter (fun x ↦ nbrR x = L[i.1]'i.2)
  have hblk_ne : ∀ i : Fin k, (blk i).Nonempty := fun i ↦ by
    have hmemS : L[i.1]'i.2 ∈ S := (hL_mem _).mp (List.getElem_mem i.2)
    obtain ⟨x, hxP, hxEq⟩ := Finset.mem_image.mp hmemS
    exact ⟨x, Finset.mem_filter.mpr ⟨hxP, hxEq⟩⟩
  have hblk_sub : ∀ i : Fin k, blk i ⊆ P := fun i ↦ Finset.filter_subset _ P
  have hblk_ord : ∀ {i j : Fin k}, i < j →
      ∀ x ∈ blk i, ∀ y ∈ blk j, nbrQ x ⊆ nbrQ y := by
    intro i j hij x hx y hy q hq
    have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
    have hyP : y ∈ P := (Finset.mem_filter.mp hy).1
    have hrx : nbrR x = L[i.1]'i.2 := (Finset.mem_filter.mp hx).2
    have hry : nbrR y = L[j.1]'j.2 := (Finset.mem_filter.mp hy).2
    have hcard : #(L[i.1]'i.2) ≤ #(L[j.1]'j.2) :=
      List.pairwise_iff_getElem.mp hL_sorted i.1 j.1 i.2 j.2 hij
    have hneq : L[i.1]'i.2 ≠ L[j.1]'j.2 := fun hEq ↦
      ne_of_lt hij (Fin.ext (List.Nodup.getElem_inj_iff hL_nd |>.mp hEq))
    have hnot_sub : ¬ (L[j.1]'j.2 ⊆ L[i.1]'i.2) := fun hsub ↦
      hneq (Finset.eq_of_subset_of_card_le hsub hcard).symm
    obtain ⟨r, hrj, hri⟩ := Finset.not_subset.mp hnot_sub
    rw [← hry] at hrj; rw [← hrx] at hri
    have hrR : r ∈ R := (Finset.mem_filter.mp hrj).1
    have hyr : G.Adj y r := (Finset.mem_filter.mp hrj).2
    have hnxr : ¬ G.Adj x r := fun h ↦ hri (Finset.mem_filter.mpr ⟨hrR, h⟩)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
      hOrd x hxP y hyP ⟨r, hrR, hyr, hnxr⟩ q (Finset.mem_filter.mp hq).1
        (Finset.mem_filter.mp hq).2⟩
  let N : Fin k → Finset V := fun i ↦ (blk i).biUnion nbrQ
  let Q_lay : Fin k → Finset V := fun i ↦
    N i \ (Finset.univ.filter (fun r : Fin k ↦ r < i)).biUnion N
  have hN_sub_Q : ∀ i, N i ⊆ Q := fun i q hq ↦ by
    obtain ⟨x, _, hxq⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hxq).1
  have hQlay_sub_Q : ∀ i, Q_lay i ⊆ Q := fun i ↦ (Finset.sdiff_subset).trans (hN_sub_Q i)
  have hR_ne : R.Nonempty := by
    obtain ⟨r, hrR, _⟩ := hMix; exact ⟨r, hrR⟩
  have hne_univ_of_sub_PQ : ∀ {U : Finset V}, U ⊆ P ∪ Q → ∃ v : V, v ∉ U := by
    intro U hU
    obtain ⟨r, hrR⟩ := hR_ne
    refine ⟨r, fun hrU ↦ ?_⟩
    rcases Finset.mem_union.mp (hU hrU) with hrP | hrQ
    · exact Finset.disjoint_left.mp hAB (hPA hrP) (hRB hrR)
    · exact Finset.disjoint_left.mp hQR hrQ hrR
  have hblk_card_le : ∀ i : Fin k, #(blk i) ≤ 1 ∧ #(Q_lay i) ≤ 1 := fun i ↦ by
    let U := blk i ∪ Q_lay i
    have hUsub : U ⊆ P ∪ Q := Finset.union_subset_union (hblk_sub i) (hQlay_sub_Q i)
    have hAU : A ∩ U = blk i := by
      ext x; simp only [Finset.mem_inter, U, Finset.mem_union]
      refine ⟨fun ⟨hxA, hx⟩ ↦ hx.elim id fun hxQ ↦
        False.elim (Finset.disjoint_left.mp hAB hxA (hQB (hQlay_sub_Q i hxQ))),
        fun hx ↦ ⟨hPA (hblk_sub i hx), Or.inl hx⟩⟩
    have hBU : B ∩ U = Q_lay i := by
      ext x; simp only [Finset.mem_inter, U, Finset.mem_union]
      refine ⟨fun ⟨hxB, hx⟩ ↦ hx.elim (fun hxP ↦
        False.elim (Finset.disjoint_left.mp hAB (hPA (hblk_sub i hxP)) hxB)) id,
        fun hx ↦ ⟨hQB (hQlay_sub_Q i hx), Or.inr hx⟩⟩
    have hmod : G.IsBipartiteBiModule (A : Set V) (B : Set V) (U : Set V) := by
      refine exists_finset_biModule_of_finset (fun b hbB hbU ↦ ?_) (fun a haA haU ↦ ?_)
      · have hP : ∀ x, x ∈ A ∧ x ∈ U ↔ x ∈ blk i := fun x ↦ by
          rw [← Finset.mem_inter, hAU]
        by_cases hbR : b ∈ R
        · by_cases hbL : b ∈ L[i.1]'i.2
          · left; intro a haA haU
            have hab : a ∈ blk i := (hP a).mp ⟨haA, haU⟩
            have : b ∈ nbrR a := by rw [(Finset.mem_filter.mp hab).2]; exact hbL
            exact (Finset.mem_filter.mp this).2
          · right; intro a haA haU hadj
            have hab : a ∈ blk i := (hP a).mp ⟨haA, haU⟩
            have : b ∈ nbrR a := Finset.mem_filter.mpr ⟨hbR, hadj⟩
            rw [(Finset.mem_filter.mp hab).2] at this
            exact hbL this
        · by_cases hbQ : b ∈ Q
          · by_cases hbPrev : ∃ r : Fin k, r < i ∧ b ∈ N r
            · obtain ⟨r, hri, hbr⟩ := hbPrev
              obtain ⟨x, hx, hxb⟩ := Finset.mem_biUnion.mp hbr
              left; intro a haA haU
              have hab : a ∈ blk i := (hP a).mp ⟨haA, haU⟩
              exact (Finset.mem_filter.mp (hblk_ord hri x hx a hab hxb)).2
            · right; intro a haA haU hadj
              have hab : a ∈ blk i := (hP a).mp ⟨haA, haU⟩
              have hbNi : b ∈ N i :=
                Finset.mem_biUnion.mpr ⟨a, hab, Finset.mem_filter.mpr ⟨hbQ, hadj⟩⟩
              have hbQlay : b ∈ Q_lay i := Finset.mem_sdiff.mpr ⟨hbNi, fun h ↦ by
                obtain ⟨r, hr, hbr⟩ := Finset.mem_biUnion.mp h
                exact hbPrev ⟨r, (Finset.mem_filter.mp hr).2, hbr⟩⟩
              exact hbU (Finset.mem_union_right _ hbQlay)
          · rcases hUnifP b hbB hbQ hbR with hall | hnone
            · left; intro a haA haU; exact hall a (hblk_sub i ((hP a).mp ⟨haA, haU⟩))
            · right; intro a haA haU; exact hnone a (hblk_sub i ((hP a).mp ⟨haA, haU⟩))
      · have hQ : ∀ x, x ∈ B ∧ x ∈ U ↔ x ∈ Q_lay i := fun x ↦ by
          rw [← Finset.mem_inter, hBU]
        by_cases haP : a ∈ P
        · have haS : nbrR a ∈ S := Finset.mem_image_of_mem nbrR haP
          obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem ((hL_mem _).mpr haS)
          let jf : Fin k := ⟨j, hj⟩
          have haj : a ∈ blk jf := Finset.mem_filter.mpr ⟨haP, hjEq.symm⟩
          have hji : jf ≠ i := fun h ↦ haU (Finset.mem_union_left _ (h ▸ haj))
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · right; intro b hbB hbU hadj
            have hbQl : b ∈ Q_lay i := (hQ b).mp ⟨hbB, hbU⟩
            have hbNot : b ∉ (Finset.univ.filter (fun r : Fin k ↦ r < i)).biUnion N :=
              (Finset.mem_sdiff.mp hbQl).2
            apply hbNot
            exact Finset.mem_biUnion.mpr ⟨jf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
              Finset.mem_biUnion.mpr ⟨a, haj,
                Finset.mem_filter.mpr ⟨hQlay_sub_Q i hbQl, hadj⟩⟩⟩
          · left; intro b hbB hbU
            have hbQl : b ∈ Q_lay i := (hQ b).mp ⟨hbB, hbU⟩
            obtain ⟨x, hx, hxb⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hbQl).1
            exact (Finset.mem_filter.mp (hblk_ord hgt x hx a haj hxb)).2
        · rcases hUnifQ a haA haP with hall | hnone
          · left; intro b hbB hbU; exact hall b (hQlay_sub_Q i ((hQ b).mp ⟨hbB, hbU⟩))
          · right; intro b hbB hbU; exact hnone b (hQlay_sub_Q i ((hQ b).mp ⟨hbB, hbU⟩))
    have ⟨hA1, hB1⟩ := finset_card_le_one_of_isBipartitePrime hprime (hne_univ_of_sub_PQ hUsub) hmod
    rw [hAU] at hA1; rw [hBU] at hB1
    exact ⟨hA1, hB1⟩
  choose p hp_mem using hblk_ne
  have hblk_eq : ∀ i : Fin k, blk i = {p i} := fun i ↦ by
    ext x
    simp only [Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hp_mem i⟩
    have h1 := (hblk_card_le i).1
    exact Finset.card_le_one.mp h1 x hx (p i) (hp_mem i)
  have hN_eq : ∀ i : Fin k, N i = nbrQ (p i) := fun i ↦ by
    simp only [N, hblk_eq i, Finset.singleton_biUnion]
  have hp_inj : Function.Injective p := fun i j hEq ↦ by
    have h1 : nbrR (p i) = L[i.1]'i.2 := (Finset.mem_filter.mp (hp_mem i)).2
    have h2 : nbrR (p j) = L[j.1]'j.2 := (Finset.mem_filter.mp (hp_mem j)).2
    rw [hEq] at h1
    exact Fin.ext (List.Nodup.getElem_inj_iff hL_nd |>.mp (h1.symm.trans h2))
  have hp_memP : ∀ i, p i ∈ P := fun i ↦ hblk_sub i (hp_mem i)
  have hp_surj : ∀ x ∈ P, ∃ i, x = p i := fun x hxP ↦ by
    obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem ((hL_mem _).mpr (Finset.mem_image_of_mem nbrR hxP))
    have hxj : x ∈ blk ⟨j, hj⟩ := Finset.mem_filter.mpr ⟨hxP, hjEq.symm⟩
    rw [hblk_eq] at hxj
    exact ⟨⟨j, hj⟩, Finset.mem_singleton.mp hxj⟩
  have hp_mono : ∀ i j : Fin k, i < j → nbrQ (p i) ⊆ nbrQ (p j) := fun i j hij ↦
    hblk_ord hij (p i) (hp_mem i) (p j) (hp_mem j)
  let Q_inf : Finset V := Q \ nbrQ (p ⟨k - 1, by omega⟩)
  have hQinf_sub : Q_inf ⊆ Q := Finset.sdiff_subset
  have hQinf_anti : ∀ x ∈ P, ∀ q ∈ Q_inf, ¬ G.Adj x q := fun x hxP q hq hadj ↦ by
    obtain ⟨i, rfl⟩ := hp_surj x hxP
    have hqQ : q ∈ Q := hQinf_sub hq
    have hq_ni : q ∈ nbrQ (p i) := Finset.mem_filter.mpr ⟨hqQ, hadj⟩
    have hq_last : q ∈ nbrQ (p ⟨k - 1, by omega⟩) := by
      by_cases hi : i = ⟨k - 1, by omega⟩
      · rwa [← hi]
      · exact hp_mono i ⟨k - 1, by omega⟩ (lt_of_le_of_ne (by
          change i.1 ≤ k - 1; omega) hi) hq_ni
    exact (Finset.mem_sdiff.mp hq).2 hq_last
  have hQinf_card : #Q_inf ≤ 1 := by
    have hUsub : Q_inf ⊆ P ∪ Q := hQinf_sub.trans Finset.subset_union_right
    have hBU : B ∩ Q_inf = Q_inf := Finset.inter_eq_right.mpr (hQinf_sub.trans hQB)
    have hmod : G.IsBipartiteBiModule (A : Set V) (B : Set V) (Q_inf : Set V) := by
      refine exists_finset_biModule_of_finset (fun b _ _ ↦ ?_) (fun a haA _ ↦ ?_)
      · right; intro a haA haQ
        exact False.elim (Finset.disjoint_left.mp hAB haA (hQB (hQinf_sub haQ)))
      · by_cases haP : a ∈ P
        · right; intro b _ hbQ; exact hQinf_anti a haP b hbQ
        · rcases hUnifQ a haA haP with hall | hnone
          · left; intro b _ hbQ; exact hall b (hQinf_sub hbQ)
          · right; intro b _ hbQ; exact hnone b (hQinf_sub hbQ)
    have ⟨_, hB1⟩ := finset_card_le_one_of_isBipartitePrime hprime (hne_univ_of_sub_PQ hUsub) hmod
    rwa [hBU] at hB1
  have h01_card : #(Q_lay ⟨0, by omega⟩) + #(Q_lay ⟨1, by omega⟩) ≤ 1 := by
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let Q01 := Q_lay i0 ∪ Q_lay i1
    let U := {p i0} ∪ Q01
    have hQ01_sub : Q01 ⊆ Q := Finset.union_subset (hQlay_sub_Q i0) (hQlay_sub_Q i1)
    have hUsub : U ⊆ P ∪ Q := Finset.union_subset
      ((Finset.singleton_subset_iff.mpr (hp_memP i0)).trans Finset.subset_union_left)
      (hQ01_sub.trans Finset.subset_union_right)
    have hBU : B ∩ U = Q01 := by
      ext x; simp only [Finset.mem_inter, U, Finset.mem_union, Finset.mem_singleton]
      refine ⟨fun ⟨hxB, hx⟩ ↦ hx.elim (fun hEq ↦
        False.elim (Finset.disjoint_left.mp hAB (hPA (hEq ▸ hp_memP i0)) hxB)) id,
        fun hx ↦ ⟨hQB (hQ01_sub hx), Or.inr hx⟩⟩
    have hmod : G.IsBipartiteBiModule (A : Set V) (B : Set V) (U : Set V) := by
      refine exists_finset_biModule_of_finset (fun b _ _ ↦ ?_) (fun a haA haU ↦ ?_)
      · by_cases h : G.Adj (p i0) b
        · left; intro a haA haU'
          rcases Finset.mem_union.mp haU' with ha0 | haQ
          · rwa [Finset.mem_singleton.mp ha0]
          · exact False.elim (Finset.disjoint_left.mp hAB haA (hQB (hQ01_sub haQ)))
        · right; intro a haA haU'
          rcases Finset.mem_union.mp haU' with ha0 | haQ
          · rwa [Finset.mem_singleton.mp ha0]
          · exact False.elim (Finset.disjoint_left.mp hAB haA (hQB (hQ01_sub haQ)))
      · have hQ : ∀ x, x ∈ B ∧ x ∈ U ↔ x ∈ Q01 := fun x ↦ by
          rw [← Finset.mem_inter, hBU]
        by_cases haP : a ∈ P
        · obtain ⟨j, rfl⟩ := hp_surj a haP
          have hj0 : j ≠ i0 := fun h ↦ haU (Finset.mem_union_left _ (by simp [h]))
          left; intro b hbB hbU
          have hb01 : b ∈ Q01 := (hQ b).mp ⟨hbB, hbU⟩
          rcases Finset.mem_union.mp hb01 with hb0 | hb1
          · have hbi0 : b ∈ nbrQ (p i0) := by
              rw [← hN_eq i0]; exact (Finset.mem_sdiff.mp hb0).1
            have h0lt : i0 < j := lt_of_le_of_ne (Nat.zero_le j.1) hj0.symm
            exact (Finset.mem_filter.mp (hp_mono i0 j h0lt hbi0)).2
          · have hbi1 : b ∈ nbrQ (p i1) := by
              rw [← hN_eq i1]; exact (Finset.mem_sdiff.mp hb1).1
            by_cases hj1 : j = i1
            · rw [hj1]; exact (Finset.mem_filter.mp hbi1).2
            · have h1lt : i1 < j := by
                change 1 < j.1
                have hjne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
                have hjne1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
                omega
              exact (Finset.mem_filter.mp (hp_mono i1 j h1lt hbi1)).2
        · rcases hUnifQ a haA haP with hall | hnone
          · left; intro b hbB hbU; exact hall b (hQ01_sub ((hQ b).mp ⟨hbB, hbU⟩))
          · right; intro b hbB hbU; exact hnone b (hQ01_sub ((hQ b).mp ⟨hbB, hbU⟩))
    have ⟨_, hB1⟩ := finset_card_le_one_of_isBipartitePrime hprime (hne_univ_of_sub_PQ hUsub) hmod
    rw [hBU] at hB1
    have hdisj01 : Disjoint (Q_lay i0) (Q_lay i1) := by
      refine Finset.disjoint_left.mpr fun q hq0 hq1 ↦ (Finset.mem_sdiff.mp hq1).2 ?_
      exact Finset.mem_biUnion.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        show i0 < i1 by change 0 < 1; omega⟩, (Finset.mem_sdiff.mp hq0).1⟩
    rwa [Finset.card_union_of_disjoint hdisj01] at hB1
  have hlast_card : #(Q_lay ⟨k - 1, by omega⟩) + #Q_inf ≤ 1 := by
    let il : Fin k := ⟨k - 1, by omega⟩
    let Qlast := Q_lay il ∪ Q_inf
    let U := {p il} ∪ Qlast
    have hQlast_sub : Qlast ⊆ Q := Finset.union_subset (hQlay_sub_Q il) hQinf_sub
    have hUsub : U ⊆ P ∪ Q := Finset.union_subset
      ((Finset.singleton_subset_iff.mpr (hp_memP il)).trans Finset.subset_union_left)
      (hQlast_sub.trans Finset.subset_union_right)
    have hBU : B ∩ U = Qlast := by
      ext x; simp only [Finset.mem_inter, U, Finset.mem_union, Finset.mem_singleton]
      refine ⟨fun ⟨hxB, hx⟩ ↦ hx.elim (fun hEq ↦
        False.elim (Finset.disjoint_left.mp hAB (hPA (hEq ▸ hp_memP il)) hxB)) id,
        fun hx ↦ ⟨hQB (hQlast_sub hx), Or.inr hx⟩⟩
    have hmod : G.IsBipartiteBiModule (A : Set V) (B : Set V) (U : Set V) := by
      refine exists_finset_biModule_of_finset (fun b _ _ ↦ ?_) (fun a haA haU ↦ ?_)
      · by_cases h : G.Adj (p il) b
        · left; intro a haA haU'
          rcases Finset.mem_union.mp haU' with ha0 | haQ
          · rwa [Finset.mem_singleton.mp ha0]
          · exact False.elim (Finset.disjoint_left.mp hAB haA (hQB (hQlast_sub haQ)))
        · right; intro a haA haU'
          rcases Finset.mem_union.mp haU' with ha0 | haQ
          · rwa [Finset.mem_singleton.mp ha0]
          · exact False.elim (Finset.disjoint_left.mp hAB haA (hQB (hQlast_sub haQ)))
      · have hQ : ∀ x, x ∈ B ∧ x ∈ U ↔ x ∈ Qlast := fun x ↦ by
          rw [← Finset.mem_inter, hBU]
        by_cases haP : a ∈ P
        · obtain ⟨j, rfl⟩ := hp_surj a haP
          have hjl : j ≠ il := fun h ↦ haU (Finset.mem_union_left _ (by simp [h]))
          have hjlt : j < il := lt_of_le_of_ne (by change j.1 ≤ k - 1; omega) hjl
          right; intro b hbB hbU hadj
          have hbl : b ∈ Qlast := (hQ b).mp ⟨hbB, hbU⟩
          rcases Finset.mem_union.mp hbl with hbl1 | hbl2
          · apply (Finset.mem_sdiff.mp hbl1).2
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩,
              by rw [hN_eq j]; exact Finset.mem_filter.mpr ⟨hQlay_sub_Q il hbl1, hadj⟩⟩
          · exact hQinf_anti (p j) (hp_memP j) b hbl2 hadj
        · rcases hUnifQ a haA haP with hall | hnone
          · left; intro b hbB hbU; exact hall b (hQlast_sub ((hQ b).mp ⟨hbB, hbU⟩))
          · right; intro b hbB hbU; exact hnone b (hQlast_sub ((hQ b).mp ⟨hbB, hbU⟩))
    have ⟨_, hB1⟩ := finset_card_le_one_of_isBipartitePrime hprime (hne_univ_of_sub_PQ hUsub) hmod
    rw [hBU] at hB1
    have hdisj : Disjoint (Q_lay il) Q_inf := by
      refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ (Finset.mem_sdiff.mp hq2).2 ?_
      rw [← hN_eq il]; exact (Finset.mem_sdiff.mp hq1).1
    rwa [Finset.card_union_of_disjoint hdisj] at hB1
  exact ⟨k, hL_len2, p, Q_lay, Q_inf, hp_inj, hp_memP, hp_surj, hp_mono,
    fun i ↦ by
      dsimp only [Q_lay]; rw [hN_eq i]; congr 1
      exact Finset.biUnion_congr rfl (fun r _ ↦ hN_eq r),
    rfl, fun i ↦ (hblk_card_le i).2,
    hQinf_card, h01_card, hlast_card⟩

/-- **Chain-Block Corollary 1 (minimum-neighborhood twin pair)**:
If every vertex of `P` has at least one neighbor in `Q`, then there exists `q₀ ∈ Q` such that at
least two vertices of `P` have `Q`-neighborhood equal to `{q₀}`, and every vertex of `P` hits `q₀`.
-/
theorem exists_minNbr_pair_of_order_law [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B P Q R : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hPA : P ⊆ A) (hQB : Q ⊆ B) (hRB : R ⊆ B) (hQR : Disjoint Q R)
    (hUnifP : ∀ b ∈ B, b ∉ Q → b ∉ R → (∀ p ∈ P, G.Adj p b) ∨ (∀ p ∈ P, ¬ G.Adj p b))
    (hUnifQ : ∀ a ∈ A, a ∉ P → (∀ q ∈ Q, G.Adj a q) ∨ (∀ q ∈ Q, ¬ G.Adj a q))
    (hOrd : ∀ p₁ ∈ P, ∀ p₂ ∈ P, (∃ r ∈ R, G.Adj p₂ r ∧ ¬ G.Adj p₁ r) →
      ∀ q ∈ Q, G.Adj p₁ q → G.Adj p₂ q)
    (hMix : ∃ r ∈ R, (∃ p ∈ P, G.Adj p r) ∧ (∃ p ∈ P, ¬ G.Adj p r))
    (hHitQ : ∀ p ∈ P, ∃ q ∈ Q, G.Adj p q) :
    ∃ q₀ ∈ Q,
      (∀ p ∈ P, G.Adj p q₀) ∧
      2 ≤ #(P.filter fun p ↦ Q.filter (G.Adj p) = {q₀}) := by
  obtain ⟨k, hk, p, Q_lay, _, hp_inj, hp_memP, hp_surj, hp_mono, hQlay_eq, _,
    hQlay_card, _, h01, _⟩ :=
    chain_block_core hbip hprime hPA hQB hRB hQR hUnifP hUnifQ hOrd hMix
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hQ0_eq : Q_lay i0 = Q.filter (G.Adj (p i0)) := by
    rw [hQlay_eq i0]
    have hemp : Finset.univ.filter (fun r : Fin k ↦ r < i0) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]; exact Nat.zero_le r.1
    simp [hemp]
  obtain ⟨q₀, hq₀Q, hq₀Adj⟩ := hHitQ (p i0) (hp_memP i0)
  have hq₀_mem : q₀ ∈ Q_lay i0 := by
    rw [hQ0_eq]; exact Finset.mem_filter.mpr ⟨hq₀Q, hq₀Adj⟩
  have hQ0_singleton : Q_lay i0 = {q₀} := by
    ext q; simp only [Finset.mem_singleton]
    exact ⟨fun hq ↦ Finset.card_le_one.mp (hQlay_card i0) q hq q₀ hq₀_mem, fun h ↦ h ▸ hq₀_mem⟩
  have hQ0_card1 : #(Q_lay i0) = 1 := by rw [hQ0_singleton, Finset.card_singleton]
  have hQ1_emp : Q_lay i1 = ∅ := Finset.card_eq_zero.mp (by dsimp [i0, i1] at hQ0_card1 ⊢; omega)
  have hNbr0 : Q.filter (G.Adj (p i0)) = {q₀} := hQ0_eq.symm.trans hQ0_singleton
  have hNbr1 : Q.filter (G.Adj (p i1)) = {q₀} := by
    have hsub1 : Q.filter (G.Adj (p i0)) ⊆ Q.filter (G.Adj (p i1)) :=
      hp_mono i0 i1 (by change 0 < 1; omega)
    have hsub2 : Q.filter (G.Adj (p i1)) ⊆ Q.filter (G.Adj (p i0)) := by
      intro q hq
      by_contra hnot
      have hmem : q ∈ Q_lay i1 := by
        rw [hQlay_eq i1, Finset.mem_sdiff]
        refine ⟨hq, fun hu ↦ ?_⟩
        obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hu
        have hr0 : r = i0 := Fin.ext (by
          have : r.1 < i1.1 := (Finset.mem_filter.mp hr).2; dsimp [i0, i1] at this ⊢; omega)
        exact hnot (hr0 ▸ hqr)
      rw [hQ1_emp] at hmem
      exact Finset.notMem_empty q hmem
    exact (Finset.Subset.antisymm hsub2 hsub1).trans hNbr0
  refine ⟨q₀, hq₀Q, fun x hxP ↦ ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := hp_surj x hxP
    by_cases hj : j = i0
    · rw [hj]; exact hq₀Adj
    · have h0lt : i0 < j := lt_of_le_of_ne (Nat.zero_le j.1) (Ne.symm hj)
      have : q₀ ∈ Q.filter (G.Adj (p j)) := hp_mono i0 j h0lt (by rw [hNbr0]; simp)
      exact (Finset.mem_filter.mp this).2
  · have hne : p i0 ≠ p i1 := fun h ↦ by
      have hval : i0.1 = i1.1 := congrArg Fin.val (hp_inj h)
      dsimp [i0, i1] at hval; omega
    have hsub : ({p i0, p i1} : Finset V) ⊆ P.filter (fun x ↦ Q.filter (G.Adj x) = {q₀}) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨hp_memP i0, hNbr0⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨hp_memP i1, hNbr1⟩
    exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

/-- **Chain-Block Corollary 2 (maximum-neighborhood twin pair)**:
If every vertex of `P` misses at least one vertex of `Q`, then there exists a proper subset
`Q_top ⊂ Q` containing `Q.filter (G.Adj p)` for all `p ∈ P`, such that at least two vertices of `P`
have `Q`-neighborhood equal to `Q_top`. -/
theorem exists_maxNbr_pair_of_order_law [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B P Q R : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hPA : P ⊆ A) (hQB : Q ⊆ B) (hRB : R ⊆ B) (hQR : Disjoint Q R)
    (hUnifP : ∀ b ∈ B, b ∉ Q → b ∉ R → (∀ p ∈ P, G.Adj p b) ∨ (∀ p ∈ P, ¬ G.Adj p b))
    (hUnifQ : ∀ a ∈ A, a ∉ P → (∀ q ∈ Q, G.Adj a q) ∨ (∀ q ∈ Q, ¬ G.Adj a q))
    (hOrd : ∀ p₁ ∈ P, ∀ p₂ ∈ P, (∃ r ∈ R, G.Adj p₂ r ∧ ¬ G.Adj p₁ r) →
      ∀ q ∈ Q, G.Adj p₁ q → G.Adj p₂ q)
    (hMix : ∃ r ∈ R, (∃ p ∈ P, G.Adj p r) ∧ (∃ p ∈ P, ¬ G.Adj p r))
    (hMissQ : ∀ p ∈ P, ∃ q ∈ Q, ¬ G.Adj p q) :
    ∃ Q_top : Finset V, Q_top ⊂ Q ∧
      (∀ p ∈ P, Q.filter (G.Adj p) ⊆ Q_top) ∧
      2 ≤ #(P.filter fun p ↦ Q.filter (G.Adj p) = Q_top) := by
  obtain ⟨k, hk, p, Q_lay, Q_inf, hp_inj, hp_memP, hp_surj, hp_mono, hQlay_eq, hQinf_eq,
    _, _, _, hlast⟩ :=
    chain_block_core hbip hprime hPA hQB hRB hQR hUnifP hUnifQ hOrd hMix
  let il : Fin k := ⟨k - 1, by omega⟩
  let il2 : Fin k := ⟨k - 2, by omega⟩
  let Q_top : Finset V := Q.filter (G.Adj (p il))
  obtain ⟨q_miss, hq_missQ, hq_miss⟩ := hMissQ (p il) (hp_memP il)
  have hq_mem_inf : q_miss ∈ Q_inf := by
    rw [hQinf_eq, Finset.mem_sdiff]
    exact ⟨hq_missQ, fun h ↦ hq_miss (Finset.mem_filter.mp h).2⟩
  have hQinf_pos : 1 ≤ #Q_inf := Finset.Nonempty.card_pos ⟨q_miss, hq_mem_inf⟩
  have hQlast_emp : Q_lay il = ∅ := Finset.card_eq_zero.mp (by dsimp [il] at ⊢; omega)
  have hNbr_il2 : Q.filter (G.Adj (p il2)) = Q_top := by
    have hsub1 : Q.filter (G.Adj (p il2)) ⊆ Q_top :=
      hp_mono il2 il (by change k - 2 < k - 1; omega)
    have hsub2 : Q_top ⊆ Q.filter (G.Adj (p il2)) := by
      intro q hq
      have hnot_lay : q ∉ Q_lay il := by rw [hQlast_emp]; exact Finset.notMem_empty q
      rw [hQlay_eq il, Finset.mem_sdiff] at hnot_lay
      have hmem_uni : q ∈ (Finset.univ.filter (fun r : Fin k ↦ r < il)).biUnion
          (fun r ↦ Q.filter (G.Adj (p r))) := by
        by_contra hnu; exact hnot_lay ⟨hq, hnu⟩
      obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hmem_uni
      have hr_le : r ≤ il2 := by
        change r.1 ≤ k - 2
        have : r.1 < k - 1 := (Finset.mem_filter.mp hr).2
        omega
      rcases eq_or_lt_of_le hr_le with rfl | hlt
      · exact hqr
      · exact hp_mono r il2 hlt hqr
    exact Finset.Subset.antisymm hsub1 hsub2
  refine ⟨Q_top, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ Q, fun hEq ↦ by
      have : q_miss ∈ Q_top := hEq.symm ▸ hq_missQ
      exact hq_miss (Finset.mem_filter.mp this).2⟩, fun x hxP ↦ ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := hp_surj x hxP
    by_cases hj : j = il
    · rw [hj]
    · exact hp_mono j il (lt_of_le_of_ne (by change j.1 ≤ k - 1; omega) hj)
  · have hne : p il2 ≠ p il := fun h ↦ by
      have hval : il2.1 = il.1 := congrArg Fin.val (hp_inj h)
      dsimp [il2, il] at hval; omega
    have hsub : ({p il2, p il} : Finset V) ⊆ P.filter (fun x ↦ Q.filter (G.Adj x) = Q_top) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨hp_memP il2, hNbr_il2⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨hp_memP il, rfl⟩
    exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

/-- **Chain-Block Corollary 3 (full-neighborhood twin pair under minimum degree `≥ 2` in `P`)**:
If every vertex of `Q` has at least two neighbors in `P`, then at least two vertices of `P` are
complete to `Q`. -/
theorem exists_fullNbr_pair_of_order_law [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B P Q R : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hPA : P ⊆ A) (hQB : Q ⊆ B) (hRB : R ⊆ B) (hQR : Disjoint Q R)
    (hUnifP : ∀ b ∈ B, b ∉ Q → b ∉ R → (∀ p ∈ P, G.Adj p b) ∨ (∀ p ∈ P, ¬ G.Adj p b))
    (hUnifQ : ∀ a ∈ A, a ∉ P → (∀ q ∈ Q, G.Adj a q) ∨ (∀ q ∈ Q, ¬ G.Adj a q))
    (hOrd : ∀ p₁ ∈ P, ∀ p₂ ∈ P, (∃ r ∈ R, G.Adj p₂ r ∧ ¬ G.Adj p₁ r) →
      ∀ q ∈ Q, G.Adj p₁ q → G.Adj p₂ q)
    (hMix : ∃ r ∈ R, (∃ p ∈ P, G.Adj p r) ∧ (∃ p ∈ P, ¬ G.Adj p r))
    (hDegQ : ∀ q ∈ Q, 2 ≤ #(P.filter fun p ↦ G.Adj p q)) :
    2 ≤ #(P.filter fun p ↦ Q.filter (G.Adj p) = Q) := by
  obtain ⟨k, hk, p, Q_lay, _, hp_inj, hp_memP, hp_surj, hp_mono, hQlay_eq, _, _, _, _, _⟩ :=
    chain_block_core hbip hprime hPA hQB hRB hQR hUnifP hUnifQ hOrd hMix
  let il : Fin k := ⟨k - 1, by omega⟩
  let il2 : Fin k := ⟨k - 2, by omega⟩
  have hfull_il : Q.filter (G.Adj (p il)) = Q := by
    ext q
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hqQ
    have hpos : (P.filter fun x ↦ G.Adj x q).Nonempty :=
      Finset.card_pos.mp (by have := hDegQ q hqQ; omega)
    obtain ⟨x, hx⟩ := hpos
    obtain ⟨j, rfl⟩ := hp_surj x (Finset.mem_filter.mp hx).1
    have hq_j : q ∈ Q.filter (G.Adj (p j)) :=
      Finset.mem_filter.mpr ⟨hqQ, (Finset.mem_filter.mp hx).2⟩
    by_cases hj : j = il
    · rw [← hj]; exact (Finset.mem_filter.mp hq_j).2
    · exact (Finset.mem_filter.mp
        (hp_mono j il (lt_of_le_of_ne (by change j.1 ≤ k - 1; omega) hj) hq_j)).2
  have hfull_il2 : Q.filter (G.Adj (p il2)) = Q := by
    ext q
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hqQ
    have h2 := hDegQ q hqQ
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < #(P.filter fun z ↦ G.Adj z q))
    have hne_il : ∃ z ∈ P, G.Adj z q ∧ z ≠ p il := by
      by_cases hxil : x = p il
      · exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2,
          fun h ↦ hxy (hxil.trans h.symm)⟩
      · exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2, hxil⟩
    obtain ⟨z, hzP, hzq, hzne⟩ := hne_il
    obtain ⟨j, rfl⟩ := hp_surj z hzP
    have hjl : j ≠ il := fun h ↦ hzne (congrArg p h)
    have hj_le : j ≤ il2 := by
      change j.1 ≤ k - 2
      have : j.1 ≠ k - 1 := fun h ↦ hjl (Fin.ext h)
      omega
    have hq_j : q ∈ Q.filter (G.Adj (p j)) := Finset.mem_filter.mpr ⟨hqQ, hzq⟩
    rcases eq_or_lt_of_le hj_le with rfl | hlt
    · exact hzq
    · exact (Finset.mem_filter.mp (hp_mono j il2 hlt hq_j)).2
  have hne : p il2 ≠ p il := fun h ↦ by
    have hval : il2.1 = il.1 := congrArg Fin.val (hp_inj h)
    dsimp [il2, il] at hval; omega
  have hsub : ({p il2, p il} : Finset V) ⊆ P.filter (fun x ↦ Q.filter (G.Adj x) = Q) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_filter.mpr ⟨hp_memP il2, hfull_il2⟩
    · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨hp_memP il, hfull_il⟩
  exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

end ChainBlock

end PaperLib.SimpleGraph
