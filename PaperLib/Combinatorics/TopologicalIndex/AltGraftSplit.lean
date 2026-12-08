/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.GraftReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split Decomposition and Graft Recombination for Alternating Greedy Trees

Reusable infrastructure (under standard Lean axioms) supporting the recursive grafting step of
Hua Wang's (2014) alternating greedy minimization theorem on finite simple trees:

1. **Leaf-weighting transport**: `SimpleGraph.LeafWeighting.comp_iso`.
2. **Split decomposition & invariants**: `SimpleGraph.edgeWeightSum_split_decomp` and
   `SimpleGraph.splitTree_graft_invariants`, decomposing a graft-reduced tree `T'` along `r ~ u_B`
   into its branch subtree `B`, top neighbor sum over `K`, and outside-leaf contribution over `L_T`.
3. **Leaf swapping & graft recombination**: `SimpleGraph.leaf_swap_edgeWeightSum_le` and
   `SimpleGraph.altGreedyStar_graft_edgeWeightSum_eq`, swapping `q` onto the minimum-neighbor-degree
   leaf `v` of `S` and grafting `altGreedyStar (q - 1) cs` at `v` with exact weighted edge sum.

## Main declarations

- `SimpleGraph.LeafWeighting.comp_iso`.
- `SimpleGraph.edgeWeightSum_split_decomp`, `SimpleGraph.splitTree_graft_invariants`.
- `SimpleGraph.leaf_swap_edgeWeightSum_le`, `SimpleGraph.altGreedyStar_graft_edgeWeightSum_eq`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Leaf-Weighting Transport Helper -/

section Helpers

private lemma altGraftCount_map_eq_filter_card {α : Type*} (s : Finset α) (g : α → ℕ) (k : ℕ) :
    (s.val.map g).count k = (s.filter fun x ↦ g x = k).card := by
  rw [Multiset.count_map, Finset.card_def]
  exact congrArg Multiset.card
    (by rw [Finset.filter_val]; exact Multiset.filter_congr fun _ _ ↦ by simp [eq_comm])

/-- Transport a `LeafWeighting` backwards along a graph isomorphism `e : A ≃g T`. -/
theorem LeafWeighting.comp_iso {U V : Type*} [Fintype U] [Fintype V]
    {A : SimpleGraph U} {T : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel T.Adj]
    {lw : Multiset ℕ} {w : V → ℕ} (hw : LeafWeighting T lw w) (e : A ≃g T) :
    LeafWeighting A lw (w ∘ e) := by
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · have ha' : 2 ≤ T.degree (e a) := by rwa [← e.degree_eq] at ha
    change w (e a) = A.degree a
    rw [hw.1 (e a) ha', e.degree_eq]
  · have hleaves : A.leaves.map e.toEquiv.toEmbedding = T.leaves := by
      ext z; rw [Finset.mem_map]
      refine ⟨fun ⟨a, ha, haz⟩ ↦ haz ▸ e.mem_leaves_iff.mpr ha, fun hz ↦ ?_⟩
      refine ⟨e.symm z, e.mem_leaves_iff.mp ?_, e.apply_symm_apply z⟩
      rw [e.apply_symm_apply]; exact hz
    have hmap : A.leaves.val.map e = T.leaves.val :=
      (Finset.map_val e.toEquiv.toEmbedding A.leaves).symm.trans (congrArg Finset.val hleaves)
    rw [← Multiset.map_map, hmap]
    exact hw.2

end Helpers

/-! ### 2. Split Decomposition and Graft Invariants -/

section SplitAndCombine

/-- Decomposes the weighted edge sum of a graft-reduced tree `T'` along `r ~ u_B` into the split
tree `B = hT'.splitTree u_B r`, the internal edges `r ~ k` for `k ∈ K`, and the leaf edges
outside `hT'.sector r u_B`. -/
theorem edgeWeightSum_split_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {T' : SimpleGraph V} [DecidableRel T'.Adj] (hT' : T'.IsTree) (hcard : 3 ≤ Fintype.card V)
    {r u_B : V} (hr : r ∈ T'.internalNodes)
    {K : Finset V} (hK_sub : K ⊆ T'.internalNodes.erase r)
    (hu_rest : u_B ∈ (T'.internalNodes.erase r) \ K)
    (hnf : T'.neighborFinset r = insert u_B K)
    (hrest_sec : ∀ z ∈ (T'.internalNodes.erase r) \ K, z ∈ hT'.sector r u_B)
    {q : ℕ} (hrdeg : T'.degree r = q)
    (w : V → ℕ) (hw : ∀ v, 2 ≤ T'.degree v → w v = T'.degree v)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f)
    [DecidablePred fun l ↦ l ∈ hT'.sector r u_B] [Fintype (hT'.splitSide u_B r)] :
    let B := hT'.splitTree u_B r
    let w_B : Option (hT'.splitSide u_B r) → ℕ := fun | none => q | some x => w x.1
    T'.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) =
      B.symEdgeWeightSum (fun a b ↦ f (w_B a) (w_B b)) (fun _ _ ↦ hf.symm _ _) +
        ∑ k ∈ K, f q (T'.degree k) +
        ∑ l ∈ T'.leaves.filter (fun l ↦ l ∉ hT'.sector r u_B),
          f (leafNeighborDeg T' l) (w l) := by
  classical
  dsimp only
  have hru : T'.Adj r u_B :=
    (mem_neighborFinset T' r u_B).mp (by rw [hnf]; exact Finset.mem_insert_self _ _)
  have hr2 : 2 ≤ T'.degree r := (hT'.mem_internalNodes_iff_two_le_degree (by omega)).mp hr
  have hu_not_K : u_B ∉ K := (Finset.mem_sdiff.mp hu_rest).2
  have hr_not_side : r ∉ hT'.splitSide u_B r := hT'.notMem_splitSide_of_adj hru.symm
  let B := hT'.splitTree u_B r
  let w_B : Option (hT'.splitSide u_B r) → ℕ := fun | none => q | some x => w x.1
  let proj : Option (hT'.splitSide u_B r) → V := fun | none => r | some x => x.1
  have hproj_inj : Function.Injective proj := by
    intro a b hab
    rcases a with _ | x <;> rcases b with _ | y
    · rfl
    · exfalso; change r = y.1 at hab; have hy := y.2; rw [← hab] at hy; exact hr_not_side hy
    · exfalso; change x.1 = r at hab; have hx := x.2; rw [hab] at hx; exact hr_not_side hx
    · exact congrArg Option.some (Subtype.ext hab)
  have hw_proj : ∀ a, w_B a = w (proj a) := fun
    | none => by simp [w_B, proj, hw r hr2, hrdeg]
    | some x => rfl
  let p_B : Sym2 V → Prop := fun e ↦
    ∃ a b : Option (hT'.splitSide u_B r), B.Adj a b ∧ e = s(proj a, proj b)
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ f (w a) (w b), fun _ _ ↦ hf.symm _ _⟩
  have hsplit₁ := Finset.sum_filter_add_sum_filter_not T'.edgeFinset p_B g
  have hB_sum : ∑ e ∈ T'.edgeFinset.filter p_B, g e =
      B.symEdgeWeightSum (fun a b ↦ f (w_B a) (w_B b)) (fun _ _ ↦ hf.symm _ _) := by
    refine (Finset.sum_bij (fun e _ ↦ Sym2.map proj e) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective hproj_inj h) (fun e he ↦ ?_) (fun e _ ↦ ?_)).symm
    · induction e using Sym2.ind with | _ a b =>
      have hab : B.Adj a b := B.mem_edgeFinset.mp he
      have hadj : T'.Adj (proj a) (proj b) := by
        rcases a with _ | x <;> rcases b with _ | y
        · exact (B.loopless.irrefl none hab).elim
        · have hx : y.1 = u_B := (hT'.splitTree_adj_none_some u_B r y).mp hab
          dsimp [proj]; rw [hx]; exact hru
        · have hx : x.1 = u_B := (hT'.splitTree_adj_some_none u_B r x).mp hab
          dsimp [proj]; rw [hx]; exact hru.symm
        · exact (hT'.splitTree_adj_some_some u_B r x y).mp hab
      exact Finset.mem_filter.mpr ⟨T'.mem_edgeFinset.mpr hadj, a, b, hab, rfl⟩
    · rcases Finset.mem_filter.mp he with ⟨_, a, b, hab, rfl⟩
      exact ⟨s(a, b), B.mem_edgeFinset.mpr hab, rfl⟩
    · induction e using Sym2.ind with | _ a b =>
      change f (w_B a) (w_B b) = f (w (proj a)) (w (proj b))
      rw [hw_proj a, hw_proj b]
  have hsplit₂ := Finset.sum_filter_add_sum_filter_not
    (T'.edgeFinset.filter fun e ↦ ¬p_B e) (fun e ↦ r ∈ e) g
  have hp_ru : p_B s(r, u_B) :=
    ⟨none, some ⟨u_B, hT'.self_mem_splitSide u_B r⟩,
      (hT'.splitTree_adj_none_some u_B r _).mpr rfl, rfl⟩
  have hK_sum : ∑ e ∈ (T'.edgeFinset.filter fun e ↦ ¬p_B e).filter (fun e ↦ r ∈ e), g e =
      ∑ k ∈ K, f q (T'.degree k) := by
    refine (Finset.sum_bij (fun k _ ↦ s(r, k)) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ _ h ↦ ?_)
      (fun e he ↦ ?_) (fun k hk ↦ ?_)).symm
    · have hrk : T'.Adj r k :=
        (mem_neighborFinset T' r k).mp (by rw [hnf]; exact Finset.mem_insert_of_mem hk)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨T'.mem_edgeFinset.mpr hrk, ?_⟩,
        Sym2.mem_mk_left _ _⟩
      rintro ⟨a, b, hab, heq⟩
      have har : ∀ x : hT'.splitSide u_B r, proj (some x) ≠ r := fun x h ↦ by
        change x.1 = r at h
        have hx := x.2
        rw [h] at hx
        exact hr_not_side hx
      have hnone : a = none ∨ b = none := by
        have hmem : r ∈ s(proj a, proj b) := heq ▸ Sym2.mem_mk_left r k
        rcases Sym2.mem_iff.mp hmem with hr1 | hr1
        · rcases a with _ | x
          · exact Or.inl rfl
          · exact (har x hr1.symm).elim
        · rcases b with _ | y
          · exact Or.inr rfl
          · exact (har y hr1.symm).elim
      have hku : k = u_B := by
        rcases hnone with rfl | rfl
        · rcases b with _ | y
          · exact (B.loopless.irrefl none hab).elim
          · have hyu : y.1 = u_B := (hT'.splitTree_adj_none_some u_B r y).mp hab
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.trans hyu
            · exact (har y h1.symm).elim
        · rcases a with _ | x
          · exact (B.loopless.irrefl none hab).elim
          · have hxu : x.1 = u_B := (hT'.splitTree_adj_some_none u_B r x).mp hab
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (har x h1.symm).elim
            · exact h2.trans hxu
      exact hu_not_K (hku ▸ hk)
    · have h1r : r ≠ k₁ := (Finset.mem_erase.mp (hK_sub hk₁)).1.symm
      rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'₂⟩
      · exact h'
      · exact (h1r h'₂.symm).elim
    · rcases Finset.mem_filter.mp he with ⟨he₁, hre⟩
      rcases Finset.mem_filter.mp he₁ with ⟨heE, hnp⟩
      induction e using Sym2.ind with | _ a b =>
      have hab : T'.Adj a b := T'.mem_edgeFinset.mp heE
      rcases Sym2.mem_iff.mp hre with rfl | rfl
      · have hbm : b ∈ insert u_B K := by rw [← hnf, mem_neighborFinset]; exact hab
        rcases Finset.mem_insert.mp hbm with rfl | hbK
        · exact (hnp hp_ru).elim
        · exact ⟨b, hbK, rfl⟩
      · have ham : a ∈ insert u_B K := by rw [← hnf, mem_neighborFinset]; exact hab.symm
        rcases Finset.mem_insert.mp ham with rfl | haK
        · exact (hnp (by rw [Sym2.eq_swap]; exact hp_ru)).elim
        · exact ⟨a, haK, Sym2.eq_swap⟩
    · have hk2 : 2 ≤ T'.degree k :=
        (hT'.mem_internalNodes_iff_two_le_degree (by omega)).mp
          (Finset.mem_of_mem_erase (hK_sub hk))
      change f q (T'.degree k) = f (w r) (w k)
      rw [hw r hr2, hw k hk2, hrdeg]
  let L_T := T'.leaves.filter fun l ↦ l ∉ hT'.sector r u_B
  let nb : V → V := fun l ↦ if h : ∃ p, T'.Adj l p then Classical.choose h else l
  have hnb_adj : ∀ l ∈ L_T, T'.Adj l (nb l) := fun l hl ↦ by
    have hl_deg : T'.degree l = 1 := mem_leaves_iff.mp (Finset.mem_filter.mp hl).1
    have hpos : ∃ p, T'.Adj l p := (T'.degree_pos_iff_exists_adj l).mp (by omega)
    simpa [nb, hpos] using Classical.choose_spec hpos
  have hpart := leaf_partition_of_graft_struct hT' hcard hr K hK_sub hu_rest hnf hrest_sec
  have hnb_K : ∀ l ∈ L_T, nb l ∈ K := fun l hl ↦ by
    rcases Finset.mem_filter.mp hl with ⟨hl_leaf, hl_nsec⟩
    exact ((hpart.2.1 l hl_leaf (nb l) (hnb_adj l hl)).1).mp hl_nsec
  have hL_sum : ∑ e ∈ (T'.edgeFinset.filter fun e ↦ ¬p_B e).filter (fun e ↦ r ∉ e), g e =
      ∑ l ∈ L_T, f (leafNeighborDeg T' l) (w l) := by
    refine (Finset.sum_bij (fun l _ ↦ s(l, nb l)) (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦ ?_)
      (fun e he ↦ ?_) (fun l hl ↦ ?_)).symm
    · have hl_leaf : l ∈ T'.leaves := (Finset.mem_filter.mp hl).1
      have hl_nsec : l ∉ hT'.sector r u_B := (Finset.mem_filter.mp hl).2
      have hpk : nb l ∈ K := hnb_K l hl
      have hp_er := hK_sub hpk
      have hlr : l ≠ r := fun h ↦ by
        have := mem_leaves_iff.mp hl_leaf; rw [h] at this; omega
      have hpr : nb l ≠ r := (Finset.mem_erase.mp hp_er).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨T'.mem_edgeFinset.mpr (hnb_adj l hl), ?_⟩, ?_⟩
      · rintro ⟨a, b, _, heq⟩
        have h1 : ∀ z, z ∈ s(proj a, proj b) → z = r ∨ z ∈ hT'.sector r u_B := fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · cases a with | none => exact Or.inl rfl | some x => exact Or.inr x.2
          · cases b with | none => exact Or.inl rfl | some y => exact Or.inr y.2
        rcases h1 l (heq ▸ Sym2.mem_mk_left _ _) with h | h
        · exact hlr h
        · exact hl_nsec h
      · intro hr_mem; rcases Sym2.mem_iff.mp hr_mem with h1 | h2
        · exact hlr h1.symm
        · exact hpr h2.symm
    · have hl₁_deg : T'.degree l₁ = 1 := mem_leaves_iff.mp (Finset.mem_filter.mp hl₁).1
      have hp₂_deg : 2 ≤ T'.degree (nb l₂) :=
        (hT'.mem_internalNodes_iff_two_le_degree (by omega)).mp
          (Finset.mem_of_mem_erase (hK_sub (hnb_K l₂ hl₂)))
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exfalso; rw [h1] at hl₁_deg; omega
    · rcases Finset.mem_filter.mp he with ⟨he₁, hrnot⟩
      rcases Finset.mem_filter.mp he₁ with ⟨heE, hnp⟩
      induction e using Sym2.ind with | _ a b =>
      have hab : T'.Adj a b := T'.mem_edgeFinset.mp heE
      have ha_r : a ≠ r := fun h ↦ hrnot (h ▸ Sym2.mem_mk_left _ _)
      have hb_r : b ≠ r := fun h ↦ hrnot (h ▸ Sym2.mem_mk_right _ _)
      have ha_nsec : a ∉ hT'.sector r u_B := fun ha ↦ by
        by_cases hb : b ∈ hT'.sector r u_B
        · exact hnp ⟨some ⟨a, ha⟩, some ⟨b, hb⟩,
            (hT'.splitTree_adj_some_some u_B r ⟨a, ha⟩ ⟨b, hb⟩).mpr hab, rfl⟩
        · have hb' : b ∈ hT'.splitSide r u_B := by
            rwa [← hT'.compl_splitSide hru.symm, Set.mem_compl_iff]
          exact hb_r (hT'.eq_endpoints_of_adj_of_mem_splitSide hru.symm hab ha hb').2
      have hb_nsec : b ∉ hT'.sector r u_B := fun hb ↦ by
        by_cases ha : a ∈ hT'.sector r u_B
        · exact hnp ⟨some ⟨a, ha⟩, some ⟨b, hb⟩,
            (hT'.splitTree_adj_some_some u_B r ⟨a, ha⟩ ⟨b, hb⟩).mpr hab, rfl⟩
        · have ha' : a ∈ hT'.splitSide r u_B := by
            rwa [← hT'.compl_splitSide hru.symm, Set.mem_compl_iff]
          exact ha_r (hT'.eq_endpoints_of_adj_of_mem_splitSide hru.symm hab.symm hb ha').2
      have ha_or : a ∈ L_T ∨ a ∈ K := by
        by_cases hl : a ∈ T'.leaves
        · exact Or.inl (Finset.mem_filter.mpr ⟨hl, ha_nsec⟩)
        · right
          have hint : a ∈ T'.internalNodes := by
            have := hT'.one_le_degree (by omega) a; rw [mem_leaves_iff] at hl
            exact (hT'.mem_internalNodes_iff_two_le_degree (by omega)).mpr (by omega)
          by_contra haK
          exact ha_nsec
            (hrest_sec a (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ha_r, hint⟩, haK⟩))
      have hb_or : b ∈ L_T ∨ b ∈ K := by
        by_cases hl : b ∈ T'.leaves
        · exact Or.inl (Finset.mem_filter.mpr ⟨hl, hb_nsec⟩)
        · right
          have hint : b ∈ T'.internalNodes := by
            have := hT'.one_le_degree (by omega) b; rw [mem_leaves_iff] at hl
            exact (hT'.mem_internalNodes_iff_two_le_degree (by omega)).mpr (by omega)
          by_contra hbK
          exact hb_nsec
            (hrest_sec b (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hb_r, hint⟩, hbK⟩))
      rcases ha_or with haL | haK <;> rcases hb_or with hbL | hbK
      · exfalso
        have h1 : T'.degree b = 1 := mem_leaves_iff.mp (Finset.mem_filter.mp hbL).1
        have h2 := two_le_degree_of_adj_leaf hT' hcard
          (mem_leaves_iff.mp (Finset.mem_filter.mp haL).1) hab
        omega
      · obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp
          (mem_leaves_iff.mp (Finset.mem_filter.mp haL).1)
        refine ⟨a, haL, ?_⟩
        rw [(huniq (nb a) (hnb_adj a haL)).trans (huniq b hab).symm]
      · obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp
          (mem_leaves_iff.mp (Finset.mem_filter.mp hbL).1)
        refine ⟨b, hbL, ?_⟩
        rw [(huniq (nb b) (hnb_adj b hbL)).trans (huniq a hab.symm).symm, Sym2.eq_swap]
      · exfalso
        have hra : T'.Adj r a :=
          (mem_neighborFinset T' r a).mp (by rw [hnf]; exact Finset.mem_insert_of_mem haK)
        have hrb : T'.Adj r b :=
          (mem_neighborFinset T' r b).mp (by rw [hnf]; exact Finset.mem_insert_of_mem hbK)
        exact not_adj_internal_of_adj_root hT' hra hrb hab.ne hab
    · have hl_deg : T'.degree l = 1 := mem_leaves_iff.mp (Finset.mem_filter.mp hl).1
      have hp_deg : 2 ≤ T'.degree (nb l) :=
        (hT'.mem_internalNodes_iff_two_le_degree (by omega)).mp
          (Finset.mem_of_mem_erase (hK_sub (hnb_K l hl)))
      change f (leafNeighborDeg T' l) (w l) = f (w l) (w (nb l))
      rw [leafNeighborDeg_eq_of_adj hl_deg (hnb_adj l hl), hw (nb l) hp_deg, hf.symm]
  rw [edgeWeightSum_def, ← hsplit₁, hB_sum, ← hsplit₂, hK_sum, hL_sum, add_assoc]

/-- Splitting a graft-reduced tree `T'` along `r ~ u_B` yields a subtree `B` that is a finite
tree on at least two vertices with internal degree sequence `d.dropLast.drop (q - 1)` and a valid
leaf weighting `q ::ₘ lw_B`. -/
theorem splitTree_graft_invariants {V : Type*} [Fintype V] [DecidableEq V] {d : List ℕ}
    (hdne : d ≠ []) (hd : IsInternalDegSeq d) (hlt : d.getLast hdne < d.dropLast.length)
    {lw : Multiset ℕ} (hbound : ∀ a ∈ lw, ∀ x ∈ d, a ≤ x)
    {T' : SimpleGraph V} [DecidableRel T'.Adj] (hT' : T'.IsTree) (hcard : 3 ≤ Fintype.card V)
    {r u_B : V} (hrdeg : T'.degree r = d.getLast hdne)
    {K : Finset V}
    (hK_diff : ((T'.internalNodes.erase r) \ K).val.map (fun v ↦ T'.degree v) =
      ↑(d.dropLast.drop (d.getLast hdne - 1)))
    (hu_rest : u_B ∈ (T'.internalNodes.erase r) \ K)
    (hnf : T'.neighborFinset r = insert u_B K)
    (hrest_sec : ∀ z ∈ (T'.internalNodes.erase r) \ K, z ∈ hT'.sector r u_B)
    {w : V → ℕ} (hw : LeafWeighting T' lw w)
    [DecidablePred fun l ↦ l ∈ hT'.sector r u_B] [Fintype (hT'.splitSide u_B r)] :
    let q := d.getLast hdne
    let d' := d.dropLast.drop (q - 1)
    let L_T := T'.leaves.filter fun l ↦ l ∉ hT'.sector r u_B
    let L_B := T'.leaves.filter fun l ↦ l ∈ hT'.sector r u_B
    let lw_T := L_T.val.map w
    let lw_B := L_B.val.map w
    let B := hT'.splitTree u_B r
    let w_B : Option (hT'.splitSide u_B r) → ℕ := fun | none => q | some x => w x.1
    B.IsTree ∧ 2 ≤ Fintype.card (Option (hT'.splitSide u_B r)) ∧ B.HasInternalDegSeq d' ∧
      LeafWeighting B (q ::ₘ lw_B) w_B ∧ lw_T + lw_B = lw ∧
      (∀ a ∈ q ::ₘ lw_B, ∀ x ∈ d', a ≤ x) ∧ d' ≠ [] := by
  classical
  dsimp only
  let q := d.getLast hdne
  let d' := d.dropLast.drop (q - 1)
  let L_T := T'.leaves.filter fun l ↦ l ∉ hT'.sector r u_B
  let L_B := T'.leaves.filter fun l ↦ l ∈ hT'.sector r u_B
  let lw_T := L_T.val.map w
  let lw_B := L_B.val.map w
  have hru : T'.Adj r u_B :=
    (mem_neighborFinset T' r u_B).mp (by rw [hnf]; exact Finset.mem_insert_self _ _)
  let B := hT'.splitTree u_B r
  let w_B : Option (hT'.splitSide u_B r) → ℕ := fun | none => q | some x => w x.1
  have hu2 : 2 ≤ T'.degree u_B :=
    (hT'.mem_internalNodes_iff_two_le_degree (by omega)).mp
      (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hu_rest).1)
  have hB_tree : B.IsTree := hT'.isTree_splitTree hru.symm
  have hB_card : 2 ≤ Fintype.card (Option (hT'.splitSide u_B r)) := by
    rw [Fintype.card_option]
    have := hT'.two_le_card_splitSide_of_two_le_degree hru.symm hu2
    omega
  have hu_not_K : u_B ∉ K := (Finset.mem_sdiff.mp hu_rest).2
  have hr_not_side : r ∉ hT'.splitSide u_B r := hT'.notMem_splitSide_of_adj hru.symm
  have hK_not_side : ∀ k ∈ K, k ∉ hT'.splitSide u_B r := fun k hk hks ↦ by
    have hrk : T'.Adj r k :=
      (mem_neighborFinset T' r k).mp (by rw [hnf]; exact Finset.mem_insert_of_mem hk)
    have hku : k ≠ u_B := fun h ↦ hu_not_K (h ▸ hk)
    exact Set.disjoint_left.mp (hT'.disjoint_sector_of_isChild_ne
      ⟨hrk, hT'.isAncestor_root r k⟩ ⟨hru, hT'.isAncestor_root r u_B⟩ hku)
      (hT'.self_mem_sector r k) hks
  let embBInt : ↥((T'.internalNodes.erase r) \ K) ↪ Option (hT'.splitSide u_B r) :=
    ⟨fun z ↦ some ⟨z.1, hrest_sec z.1 z.2⟩, fun _ _ h ↦ by
      injection h with h'; injection h' with h''; exact Subtype.ext h''⟩
  have hB_int_eq : B.internalNodes = ((T'.internalNodes.erase r) \ K).attach.map embBInt := by
    ext x; rw [Finset.mem_map]
    rcases x with _ | x
    · constructor
      · intro hnone
        have h1 : B.degree none = 1 := hT'.degree_splitTree_none u_B r
        rw [mem_internalNodes_iff] at hnone
        omega
      · rintro ⟨_, -, h⟩; cases h
    · rw [hT'.mem_internalNodes_splitTree_some_iff hru.symm x]
      constructor
      · intro hx_int
        have hxr : x.1 ≠ r := fun h ↦ by have hx := x.2; rw [h] at hx; exact hr_not_side hx
        have hx_nK : x.1 ∉ K := fun h ↦ hK_not_side x.1 h x.2
        have hx_mem : x.1 ∈ (T'.internalNodes.erase r) \ K :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxr, hx_int⟩, hx_nK⟩
        exact ⟨⟨x.1, hx_mem⟩, Finset.mem_attach _ _, rfl⟩
      · rintro ⟨z, -, hzx⟩
        cases hzx
        exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp z.2).1
  have hB_filt : Finset.univ.filter (fun v ↦ 2 ≤ B.degree v) = B.internalNodes := by
    ext v; simp [hB_tree.mem_internalNodes_iff_two_le_degree hB_card]
  have hB_has : B.HasInternalDegSeq d' := by
    rw [hasInternalDegSeq_def]
    change (Finset.univ.filter fun v ↦ 2 ≤ B.degree v).val.map (fun v ↦ B.degree v) = ↑d'
    rw [hB_filt, hB_int_eq, Finset.map_val, Multiset.map_map]
    have hdeg_map : (((T'.internalNodes.erase r) \ K).attach.val.map
        (fun z : ↥((T'.internalNodes.erase r) \ K) ↦
          B.degree (some ⟨z.1, hrest_sec z.1 z.2⟩))) =
        ((T'.internalNodes.erase r) \ K).val.map (fun v ↦ T'.degree v) := by
      have hsub : ((T'.internalNodes.erase r) \ K).val =
          ((T'.internalNodes.erase r) \ K).attach.val.map Subtype.val := by
        rw [Finset.attach_val, Multiset.attach_map_val]
      conv_rhs => rw [hsub, Multiset.map_map]
      exact Multiset.map_congr rfl fun z _ ↦ hT'.degree_splitTree_some hru.symm _
    change Multiset.map (fun z : ↥((T'.internalNodes.erase r) \ K) ↦
      B.degree (some ⟨z.1, hrest_sec z.1 z.2⟩)) _ = ↑d'
    rw [hdeg_map]
    exact hK_diff
  have hB_w : LeafWeighting B (q ::ₘ lw_B) w_B := by
    refine ⟨fun v hv2 ↦ ?_, ?_⟩
    · rcases v with _ | x
      · have h1 : B.degree none = 1 := hT'.degree_splitTree_none u_B r
        omega
      · change w x.1 = B.degree (some x)
        rw [hT'.degree_splitTree_some hru.symm x]
        exact hw.1 x.1 ((hT'.degree_splitTree_some hru.symm x) ▸ hv2)
    · have hnone_mem : (none : Option (hT'.splitSide u_B r)) ∈ B.leaves := by
        rw [mem_leaves_iff]; exact hT'.degree_splitTree_none u_B r
      let embLB : ↥L_B ↪ Option (hT'.splitSide u_B r) :=
        ⟨fun l ↦ some ⟨l.1, (Finset.mem_filter.mp l.2).2⟩, fun _ _ h ↦ by
          injection h with h'; injection h' with h''; exact Subtype.ext h''⟩
      have hB_er : B.leaves.erase none = L_B.attach.map embLB := by
        ext x; rw [Finset.mem_erase, Finset.mem_map]
        rcases x with _ | x
        · simp
        · constructor
          · rintro ⟨-, hx_leaf⟩
            rw [mem_leaves_iff, hT'.degree_splitTree_some hru.symm x] at hx_leaf
            have hx_mem : x.1 ∈ L_B := Finset.mem_filter.mpr ⟨mem_leaves_iff.mpr hx_leaf, x.2⟩
            exact ⟨⟨x.1, hx_mem⟩, Finset.mem_attach _ _, rfl⟩
          · rintro ⟨l, -, hl⟩
            have hl_eq : l.1 = x.1 :=
              congrArg (fun o : Option (hT'.splitSide u_B r) ↦ o.elim r Subtype.val) hl
            refine ⟨Option.some_ne_none x, ?_⟩
            rw [mem_leaves_iff, hT'.degree_splitTree_some hru.symm x, ← hl_eq]
            exact mem_leaves_iff.mp (Finset.mem_filter.mp l.2).1
      have hB_val : B.leaves.val = none ::ₘ (B.leaves.erase none).val := by
        rw [Finset.erase_val, Multiset.cons_erase hnone_mem]
      rw [hB_val, Multiset.map_cons, hB_er, Finset.map_val, Multiset.map_map]
      change q ::ₘ L_B.attach.val.map (fun l : L_B ↦ w l.1) = q ::ₘ L_B.val.map w
      have hsub : L_B.val = L_B.attach.val.map Subtype.val := by
        rw [Finset.attach_val, Multiset.attach_map_val]
      conv_rhs => rw [hsub, Multiset.map_map]
      rfl
  have hpart_lw : lw_T + lw_B = lw := by
    have hdisj : Disjoint L_T L_B := Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : L_T ∪ L_B = T'.leaves := by
      ext x; simp only [L_T, L_B, Finset.mem_union, Finset.mem_filter]; tauto
    have hdu : L_T.disjUnion L_B hdisj = T'.leaves := by
      rw [Finset.disjUnion_eq_union]; exact hunion
    have hval : T'.leaves.val = L_T.val + L_B.val := by
      rw [← hdu, Finset.disjUnion_val]
    rw [← hw.2, hval, Multiset.map_add]
  have hbound_B : ∀ a ∈ q ::ₘ lw_B, ∀ x ∈ d', a ≤ x := by
    intro a ha x hx
    have hx_d : x ∈ d := d.dropLast_sublist.subset (List.mem_of_mem_drop hx)
    rcases Multiset.mem_cons.mp ha with rfl | ha_B
    · exact List.getLast_le_of_pairwise hd.1 hdne hx_d
    · have ha_lw : a ∈ lw := by rw [← hpart_lw]; exact Multiset.mem_add.mpr (Or.inr ha_B)
      exact hbound a ha_lw x hx_d
  have hd'_ne : d' ≠ [] := by
    rw [← List.length_pos_iff]
    have hq2 : 2 ≤ q := hd.ge_two (List.getLast_mem hdne)
    simp only [d', List.length_drop]
    omega
  exact ⟨hB_tree, hB_card, hB_has, hB_w, hpart_lw, hbound_B, hd'_ne⟩

end SplitAndCombine

/-! ### 3. Leaf Swapping and Graft Recombination -/

section LeafSwapAndRecombine

/-- Swapping the weight `q` onto a minimum-leaf-neighbor-degree leaf `v` of `S` preserves
`LeafWeighting` and does not increase the crossing-kernel edge-weight sum. -/
theorem leaf_swap_edgeWeightSum_le {W : Type*} [Fintype W] [DecidableEq W]
    {S : SimpleGraph W} [DecidableRel S.Adj] (hS : S.IsTree) (hcard : 3 ≤ Fintype.card W)
    {q : ℕ} {lw_B : Multiset ℕ} {w_S : W → ℕ} (hw_S : LeafWeighting S (q ::ₘ lw_B) w_S)
    (hle_q : ∀ a ∈ q ::ₘ lw_B, a ≤ q) {v : W} (hv : S.degree v = 1)
    (hmin : ∀ (l w : W), S.degree l = 1 → S.Adj l w → ∀ u, S.Adj v u → S.degree u ≤ S.degree w)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    ∃ w_S' : W → ℕ,
      LeafWeighting S (q ::ₘ lw_B) w_S' ∧ w_S' v = q ∧ (S.leaves.erase v).val.map w_S' = lw_B ∧
      S.symEdgeWeightSum (fun a b ↦ f (w_S' a) (w_S' b)) (fun _ _ ↦ hf.symm _ _) ≤
        S.symEdgeWeightSum (fun a b ↦ f (w_S a) (w_S b)) (fun _ _ ↦ hf.symm _ _) := by
  classical
  have hv_mem : v ∈ S.leaves := mem_leaves_iff.mpr hv
  have hq_mem : q ∈ S.leaves.val.map w_S := by
    rw [hw_S.2]; exact Multiset.mem_cons_self _ _
  obtain ⟨lq, hlq_leaf, hlq_w⟩ := Multiset.mem_map.mp hq_mem
  have heq_erase : ∀ w' : W → ℕ, S.leaves.val.map w' = q ::ₘ lw_B → w' v = q →
      (S.leaves.erase v).val.map w' = lw_B := fun w' hmap hwv ↦ by
    have hcons : w' v ::ₘ (S.leaves.erase v).val.map w' = q ::ₘ lw_B := by
      rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase hv_mem]; exact hmap
    rw [hwv, ← Multiset.singleton_add, ← Multiset.singleton_add q] at hcons
    exact add_left_cancel hcons
  by_cases hlv : lq = v
  · have hwv : w_S v = q := hlv ▸ hlq_w
    exact ⟨w_S, hw_S, hwv, heq_erase w_S hw_S.2 hwv, le_rfl⟩
  · let w' : W → ℕ := fun z ↦ if z = v then q else if z = lq then w_S v else w_S z
    have hw'v : w' v = q := by simp [w']
    have hw'lq : w' lq = w_S v := by simp [w', hlv]
    have hw'int : ∀ z, 2 ≤ S.degree z → w' z = S.degree z := fun z hz ↦ by
      have hzv : z ≠ v := fun h ↦ by rw [h] at hz; omega
      have hzlq : z ≠ lq := fun h ↦ by rw [h] at hz; have := mem_leaves_iff.mp hlq_leaf; omega
      simp only [w', hzv, ↓reduceIte, hzlq]
      exact hw_S.1 z hz
    have hw'map : S.leaves.val.map w' = q ::ₘ lw_B := by
      have hlq_er : lq ∈ S.leaves.erase v := Finset.mem_erase.mpr ⟨hlv, hlq_leaf⟩
      let R := (S.leaves.erase v).erase lq
      have hval : S.leaves.val = v ::ₘ lq ::ₘ R.val := by
        have h1 : (S.leaves.erase v).val = lq ::ₘ R.val := by
          rw [show R.val = (S.leaves.erase v).val.erase lq from Finset.erase_val _ _,
            Multiset.cons_erase hlq_er]
        rw [← h1, Finset.erase_val, Multiset.cons_erase hv_mem]
      have hR_eq : R.val.map w' = R.val.map w_S := by
        refine Multiset.map_congr rfl fun z hz ↦ ?_
        have h1 : z ≠ lq := (Finset.mem_erase.mp hz).1
        have h2 : z ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
        simp [w', h1, h2]
      rw [hval, Multiset.map_cons, Multiset.map_cons, hw'v, hw'lq, hR_eq]
      conv_lhs => rw [← hlq_w, Multiset.cons_swap]
      rw [← Multiset.map_cons, ← Multiset.map_cons, ← hval]
      exact hw_S.2
    have hsum_le :
        S.symEdgeWeightSum (fun a b ↦ f (w' a) (w' b)) (fun _ _ ↦ hf.symm _ _) ≤
          S.symEdgeWeightSum (fun a b ↦ f (w_S a) (w_S b)) (fun _ _ ↦ hf.symm _ _) := by
      have hlq_deg : S.degree lq = 1 := mem_leaves_iff.mp hlq_leaf
      obtain ⟨uv, huv_adj, huv_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      obtain ⟨uq, huq_adj, huq_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hlq_deg
      have huv2 : 2 ≤ S.degree uv := two_le_degree_of_adj_leaf hS hcard hv huv_adj
      have huq2 : 2 ≤ S.degree uq := two_le_degree_of_adj_leaf hS hcard hlq_deg huq_adj
      have hne_pair : s(v, uv) ≠ s(lq, uq) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hlv h1.symm
        · rw [h1] at hv; omega
      let E₁ := S.edgeFinset.erase s(v, uv)
      let R_E := E₁.erase s(lq, uq)
      have hv_memE : s(v, uv) ∈ S.edgeFinset := S.mem_edgeFinset.mpr huv_adj
      have hq_memE : s(lq, uq) ∈ E₁ :=
        Finset.mem_erase.mpr ⟨hne_pair.symm, S.mem_edgeFinset.mpr huq_adj⟩
      let g' : Sym2 W → ℝ := Sym2.lift ⟨fun a b ↦ f (w' a) (w' b), fun _ _ ↦ hf.symm _ _⟩
      let g₀ : Sym2 W → ℝ := Sym2.lift ⟨fun a b ↦ f (w_S a) (w_S b), fun _ _ ↦ hf.symm _ _⟩
      have hrest : ∑ e ∈ R_E, g' e = ∑ e ∈ R_E, g₀ e := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rcases Finset.mem_erase.mp he with ⟨hneq, he₁⟩
        rcases Finset.mem_erase.mp he₁ with ⟨hnev, heS⟩
        induction e using Sym2.ind with | _ a b =>
        have hab : S.Adj a b := S.mem_edgeFinset.mp heS
        have hav : a ≠ v := fun h ↦
          hnev (by subst h; rw [(huv_uniq b hab).trans (huv_uniq uv huv_adj).symm])
        have hbv : b ≠ v := fun h ↦
          hnev (by
            subst h
            rw [Sym2.eq_swap, (huv_uniq a hab.symm).trans (huv_uniq uv huv_adj).symm])
        have haq : a ≠ lq := fun h ↦
          hneq (by subst h; rw [(huq_uniq b hab).trans (huq_uniq uq huq_adj).symm])
        have hbq : b ≠ lq := fun h ↦
          hneq (by
            subst h
            rw [Sym2.eq_swap, (huq_uniq a hab.symm).trans (huq_uniq uq huq_adj).symm])
        change f (w' a) (w' b) = f (w_S a) (w_S b)
        simp [w', hav, hbv, haq, hbq]
      have hs' : S.symEdgeWeightSum (fun a b ↦ f (w' a) (w' b)) (fun _ _ ↦ hf.symm _ _) =
          g' s(v, uv) + g' s(lq, uq) + ∑ e ∈ R_E, g' e := by
        rw [edgeWeightSum_def, ← Finset.add_sum_erase S.edgeFinset g' hv_memE,
          ← Finset.add_sum_erase E₁ g' hq_memE]
        ring
      have hs₀ : S.symEdgeWeightSum (fun a b ↦ f (w_S a) (w_S b)) (fun _ _ ↦ hf.symm _ _) =
          g₀ s(v, uv) + g₀ s(lq, uq) + ∑ e ∈ R_E, g₀ e := by
        rw [edgeWeightSum_def, ← Finset.add_sum_erase S.edgeFinset g₀ hv_memE,
          ← Finset.add_sum_erase E₁ g₀ hq_memE]
        ring
      have hw_uv : w_S uv = S.degree uv ∧ w' uv = S.degree uv :=
        ⟨hw_S.1 uv huv2, hw'int uv huv2⟩
      have hw_uq : w_S uq = S.degree uq ∧ w' uq = S.degree uq :=
        ⟨hw_S.1 uq huq2, hw'int uq huq2⟩
      have hw_le : w_S v ≤ q :=
        hle_q _ (by rw [← hw_S.2]; exact Multiset.mem_map.mpr ⟨v, hv_mem, rfl⟩)
      have hdeg_le : S.degree uv ≤ S.degree uq := hmin lq uq hlq_deg huq_adj uv huv_adj
      have hcross := hf.crossing hw_le hdeg_le
      have hv_eq' : g' s(v, uv) = f q (S.degree uv) := by
        change f (w' v) (w' uv) = f q (S.degree uv); rw [hw'v, hw_uv.2]
      have hq_eq' : g' s(lq, uq) = f (w_S v) (S.degree uq) := by
        change f (w' lq) (w' uq) = f (w_S v) (S.degree uq); rw [hw'lq, hw_uq.2]
      have hv_eq₀ : g₀ s(v, uv) = f (w_S v) (S.degree uv) := by
        change f (w_S v) (w_S uv) = f (w_S v) (S.degree uv); rw [hw_uv.1]
      have hq_eq₀ : g₀ s(lq, uq) = f q (S.degree uq) := by
        change f (w_S lq) (w_S uq) = f q (S.degree uq); rw [hlq_w, hw_uq.1]
      linarith
    exact ⟨w', ⟨hw'int, hw'map⟩, hw'v, heq_erase w' hw'map hw'v, hsum_le⟩

/-- Recombines `S` and `altGreedyStar (q - 1) cs` at leaf `v` of `S`, producing a `LeafWeighting`
`w_G` on the grafted tree `G` whose edge-weight sum equals the sum over `S` plus the `K` and
`L_T` terms of the split decomposition. -/
theorem altGreedyStar_graft_edgeWeightSum_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {q : ℕ} (hq : 2 ≤ q) {cs : List ℕ}
    (hcs_len : cs.length = q - 1) (hcs2 : ∀ x ∈ cs, 2 ≤ x)
    {S : SimpleGraph W} [DecidableRel S.Adj] (hS : S.IsTree)
    {v : W} (hv : S.degree v = 1) {lw_B : Multiset ℕ} {w_S' : W → ℕ}
    (hw_S'_int : ∀ z, 2 ≤ S.degree z → w_S' z = S.degree z) (hw_S'_v : w_S' v = q)
    (hlw_B : (S.leaves.erase v).val.map w_S' = lw_B)
    {T' : SimpleGraph V} [DecidableRel T'.Adj] (hT' : T'.IsTree) (hcardV : 3 ≤ Fintype.card V)
    {r u_B : V} (hr : r ∈ T'.internalNodes) {K : Finset V} (hK_sub : K ⊆ T'.internalNodes.erase r)
    (hK_map : K.val.map (fun x ↦ T'.degree x) = ↑cs)
    (hu_rest : u_B ∈ (T'.internalNodes.erase r) \ K)
    (hnf : T'.neighborFinset r = insert u_B K)
    (hrest_sec : ∀ z ∈ (T'.internalNodes.erase r) \ K, z ∈ hT'.sector r u_B)
    (w : V → ℕ)
    (hanti : ∀ l₁ ∈ T'.leaves, l₁ ∉ hT'.sector r u_B →
      ∀ l₂ ∈ T'.leaves, l₂ ∉ hT'.sector r u_B →
        leafNeighborDeg T' l₁ < leafNeighborDeg T' l₂ → w l₂ ≤ w l₁)
    [DecidablePred fun l ↦ l ∈ hT'.sector r u_B] {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    let T₀ := altGreedyStar (q - 1) cs
    let r₀ := altGreedyStarRoot (q - 1) cs
    let G := graftAtLeaf S v T₀ r₀
    let L_T := T'.leaves.filter fun l ↦ l ∉ hT'.sector r u_B
    let lw := L_T.val.map w + lw_B
    ∃ w_G : W ⊕ {y : AltGreedyStarVert (q - 1) cs // y ≠ r₀} → ℕ,
      LeafWeighting G lw w_G ∧
      G.symEdgeWeightSum (fun a b ↦ f (w_G a) (w_G b)) (fun _ _ ↦ hf.symm _ _) =
        S.symEdgeWeightSum (fun a b ↦ f (w_S' a) (w_S' b)) (fun _ _ ↦ hf.symm _ _) +
          ∑ k ∈ K, f q (T'.degree k) +
          ∑ l ∈ L_T, f (leafNeighborDeg T' l) (w l) := by
  classical
  dsimp only
  let T₀ := altGreedyStar (q - 1) cs
  let r₀ := altGreedyStarRoot (q - 1) cs
  let G := graftAtLeaf S v T₀ r₀
  let L_T := T'.leaves.filter fun l ↦ l ∉ hT'.sector r u_B
  let lw_T := L_T.val.map w
  let lw := lw_T + lw_B
  have hr₀_eq : r₀ = none := altGreedyStarRoot_eq_none (q - 1) cs
  have hmin : min (q - 1) cs.length = q - 1 := by omega
  have hr₀_deg : T₀.degree r₀ = q - 1 := degree_altGreedyStar_root (q - 1) cs
  have hG_tree : G.IsTree := isTree_graftAtLeaf hS (isTree_altGreedyStar (q - 1) cs) v r₀
  have hG_deg_v : G.degree (.inl v) = q := by
    change (graftAtLeaf S v T₀ r₀).degree (.inl v) = q
    rw [degree_graftAtLeaf_inl_self, hv, hr₀_deg]; omega
  have hG_deg_inl_ne : ∀ a : W, a ≠ v → G.degree (.inl a) = S.degree a := fun a ha ↦
    degree_graftAtLeaf_inl_ne S v T₀ r₀ ha
  have hG_deg_inr : ∀ x : {y : AltGreedyStarVert (q - 1) cs // y ≠ r₀},
      G.degree (.inr x) = T₀.degree x.1 := fun x ↦ degree_graftAtLeaf_inr S v T₀ r₀ x
  let R_G : Finset (W ⊕ {y : AltGreedyStarVert (q - 1) cs // y ≠ r₀}) :=
    G.leaves.filter fun | .inl _ => false | .inr _ => true
  have hR_G_sub : R_G ⊆ G.leaves := Finset.filter_subset _ _
  let P_idx := Σ i : Fin (min (q - 1) cs.length), Fin (cs.getD i.1 0 - 1)
  let toRG : P_idx → W ⊕ {y : AltGreedyStarVert (q - 1) cs // y ≠ r₀} :=
    fun p ↦ .inr ⟨some (.inr p), by simp [hr₀_eq]⟩
  have htoRG_inj : Function.Injective toRG := fun p₁ p₂ h ↦ by
    cases h; rfl
  have hR_G_eq : R_G = Finset.univ.image toRG := by
    ext z; rw [Finset.mem_filter, Finset.mem_image]
    rcases z with a | ⟨y, hy⟩
    · simp
    · constructor
      · rintro ⟨hz, _⟩
        have hy_deg : T₀.degree y = 1 := by
          rw [← hG_deg_inr ⟨y, hy⟩]; exact mem_leaves_iff.mp hz
        rcases y with _ | (i | p)
        · exact (hy hr₀_eq).elim
        · exfalso
          have hdi := degree_altGreedyStar_inl (q - 1) cs hcs2 i
          have hilt : i.1 < min (q - 1) cs.length := by rw [hmin]; exact i.2
          have hge2 : 2 ≤ cs.getD i.1 0 := by
            have hi_cs : i.1 < cs.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_cs]
            exact hcs2 _ (List.getElem_mem hi_cs)
          split_ifs at hdi
          rw [hdi] at hy_deg; omega
        · exact ⟨p, Finset.mem_univ p, rfl⟩
      · rintro ⟨p, -, hzp⟩
        rw [← hzp]
        refine ⟨mem_leaves_iff.mpr ?_, rfl⟩
        change G.degree (.inr ⟨some (.inr p), _⟩) = 1
        rw [hG_deg_inr, degree_altGreedyStar_inr]
  have hcs_sum_univ : (cs.map (· - 1)).sum =
      ∑ i : Fin (min (q - 1) cs.length), (cs.getD i.1 0 - 1) := by
    let e : Fin (min (q - 1) cs.length) ≃ Fin cs.length := finCongr (by omega)
    rw [Fintype.sum_equiv e _ (fun j ↦ cs[j.1] - 1) fun i ↦ by
      have hi : i.1 < cs.length := by omega
      simp [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]]
    rw [← List.sum_ofFn]
    have hcs_ofFn : List.ofFn (fun j : Fin cs.length ↦ cs[j]) = cs := List.ofFn_getElem
    have hof : List.ofFn (fun j : Fin cs.length ↦ cs[j.1] - 1) = cs.map (· - 1) := by
      conv_rhs => rw [← hcs_ofFn, List.map_ofFn]
      rfl
    rw [hof]
  have hpart := leaf_partition_of_graft_struct hT' hcardV hr K hK_sub hu_rest hnf hrest_sec
  have hR_G_card : R_G.card = lw_T.card := by
    rw [hR_G_eq, Finset.card_image_of_injective _ htoRG_inj, Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← hcs_sum_univ]
    have hLT_c : lw_T.card = ∑ k ∈ K, (T'.degree k - 1) := by
      simp only [lw_T, Multiset.card_map, ← Finset.card_def]; exact hpart.2.2
    rw [hLT_c, Finset.sum_eq_multiset_sum]
    have hm_eq : (K.val.map fun k ↦ T'.degree k - 1) = (cs.map (· - 1) : List ℕ) := by
      have h1 := congrArg (Multiset.map (· - 1)) hK_map
      simpa [Multiset.map_map, Function.comp_def] using h1
    rw [hm_eq, Multiset.sum_coe]
  let fallback : W ⊕ {y : AltGreedyStarVert (q - 1) cs // y ≠ r₀} → ℕ :=
    fun | .inl a => w_S' a | .inr _ => 0
  obtain ⟨w_G, hw_G_int, hw_G_fb, hw_G_R, hanti_G⟩ :=
    exists_canonicalLeafWeights G R_G hR_G_sub lw_T hR_G_card fallback
  have hw_G_inl : ∀ a : W, w_G (.inl a) = w_S' a := fun a ↦ by
    by_cases hav : a = v
    · subst hav
      have h2 : 2 ≤ G.degree (.inl a) := by rw [hG_deg_v]; exact hq
      rw [hw_G_int (.inl a) h2, hG_deg_v, hw_S'_v]
    · by_cases ha2 : 2 ≤ S.degree a
      · have h2 : 2 ≤ G.degree (.inl a) := by rw [hG_deg_inl_ne a hav]; exact ha2
        rw [hw_G_int (.inl a) h2, hG_deg_inl_ne a hav, hw_S'_int a ha2]
      · have hlt2 : G.degree (.inl a) < 2 := by rw [hG_deg_inl_ne a hav]; omega
        have hnot : (Sum.inl a : W ⊕ {y : AltGreedyStarVert (q - 1) cs // y ≠ r₀}) ∉ R_G := by
          simp [R_G]
        exact hw_G_fb (.inl a) hnot hlt2
  have hL_G_eq : G.leaves.filter (fun z ↦ ¬match z with | .inl _ => false | .inr _ => true) =
      (S.leaves.erase v).map Function.Embedding.inl := by
    ext z; rw [Finset.mem_filter, Finset.mem_map]
    rcases z with a | x
    · simp only [Bool.false_eq_true, not_false_eq_true, and_true, mem_leaves_iff,
        Function.Embedding.inl_apply, Sum.inl.injEq, Finset.mem_erase, exists_eq_right]
      by_cases hav : a = v
      · subst hav; simp only [hG_deg_v, ne_eq, not_true_eq_false, false_and, iff_false]; omega
      · rw [hG_deg_inl_ne a hav]; exact ⟨fun ha ↦ ⟨hav, ha⟩, fun h ↦ h.2⟩
    · simp
  have hw_G_leaf : LeafWeighting G lw w_G := by
    refine ⟨hw_G_int, ?_⟩
    have hdisj : Disjoint R_G (G.leaves.filter fun z ↦
        ¬match z with | .inl _ => false | .inr _ => true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : R_G ∪ G.leaves.filter (fun z ↦
        ¬match z with | .inl _ => false | .inr _ => true) = G.leaves := by
      ext z; simp only [R_G, Finset.mem_union, Finset.mem_filter]; tauto
    have hdu : R_G.disjUnion (G.leaves.filter fun z ↦
        ¬match z with | .inl _ => false | .inr _ => true) hdisj = G.leaves := by
      rw [Finset.disjUnion_eq_union]; exact hunion
    have hval : G.leaves.val = R_G.val + (G.leaves.filter fun z ↦
        ¬match z with | .inl _ => false | .inr _ => true).val := by
      conv_lhs => rw [← hdu, Finset.disjUnion_val]
    rw [hval, Multiset.map_add, hw_G_R, hL_G_eq, Finset.map_val, Multiset.map_map]
    have hmap_inl : (S.leaves.erase v).val.map (w_G ∘ Function.Embedding.inl) = lw_B := by
      rw [← hlw_B]; exact Multiset.map_congr rfl fun a _ ↦ hw_G_inl a
    rw [hmap_inl]
  have hp_nd_G : ∀ p : P_idx, leafNeighborDeg G (toRG p) = cs.getD p.1.1 0 := fun p ↦ by
    let nb_p : W ⊕ {y : AltGreedyStarVert (q - 1) cs // y ≠ r₀} :=
      .inr ⟨some (.inl ⟨p.1.1, lt_of_lt_of_le p.1.2 (min_le_left _ _)⟩), by simp [hr₀_eq]⟩
    have hl_deg : G.degree (toRG p) = 1 := by
      change G.degree (.inr _) = 1; rw [hG_deg_inr, degree_altGreedyStar_inr]
    have hadj_p : G.Adj (toRG p) nb_p := by
      change T₀.Adj (some (.inr p)) (some (.inl _))
      exact rfl
    rw [leafNeighborDeg_eq_of_adj hl_deg hadj_p, hG_deg_inr,
      degree_altGreedyStar_inl (q - 1) cs hcs2]
    have hlt : p.1.1 < min (q - 1) cs.length := p.1.2
    simp [hlt]
  have hM_eq : R_G.val.map (fun l ↦ (leafNeighborDeg G l, w_G l)) =
      L_T.val.map (fun l ↦ (leafNeighborDeg T' l, w l)) := by
    refine Multiset.pair_eq_of_antitone ?_ ?_ ?_ ?_
    · rw [Multiset.map_map, Multiset.map_map]
      refine Multiset.ext.mpr fun m ↦ ?_
      change (R_G.val.map (leafNeighborDeg G)).count m =
        (L_T.val.map (leafNeighborDeg T')).count m
      rw [altGraftCount_map_eq_filter_card, altGraftCount_map_eq_filter_card]
      have hru : T'.Adj r u_B :=
        (mem_neighborFinset T' r u_B).mp (by rw [hnf]; exact Finset.mem_insert_self _ _)
      have hu_not_K : u_B ∉ K := (Finset.mem_sdiff.mp hu_rest).2
      have hK_not_sec : ∀ k ∈ K, k ∉ hT'.sector r u_B := fun k hk hks ↦ by
        have hrk : T'.Adj r k :=
          (mem_neighborFinset T' r k).mp (by rw [hnf]; exact Finset.mem_insert_of_mem hk)
        have hku : k ≠ u_B := fun h ↦ hu_not_K (h ▸ hk)
        exact Set.disjoint_left.mp (hT'.disjoint_sector_of_isChild_ne
          ⟨hrk, hT'.isAncestor_root r k⟩ ⟨hru, hT'.isAncestor_root r u_B⟩ hku)
          (hT'.self_mem_sector r k) hks
      let fiberK : V → Finset V := fun k ↦ (T'.neighborFinset k).erase r
      have hpartK : L_T.filter (fun l ↦ leafNeighborDeg T' l = m) =
          (K.filter fun k ↦ T'.degree k = m).biUnion fiberK := by
        ext l
        simp only [L_T, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase,
          mem_neighborFinset, fiberK]
        constructor
        · rintro ⟨⟨hl, hl_nsec⟩, hlnd⟩
          obtain ⟨k, hlk, _⟩ := degree_eq_one_iff_existsUnique_adj.mp (mem_leaves_iff.mp hl)
          have hkK : k ∈ K := ((hpart.2.1 l hl k hlk).1).mp hl_nsec
          have hkr : k ≠ r := (Finset.mem_erase.mp (hK_sub hkK)).1
          have hlr : l ≠ r := fun h ↦ by
            have hl_deg := mem_leaves_iff.mp hl
            have hr_deg := (hT'.mem_internalNodes_iff_two_le_degree (by omega)).mp hr
            rw [h] at hl_deg; omega
          rw [leafNeighborDeg_eq_of_adj (mem_leaves_iff.mp hl) hlk] at hlnd
          exact ⟨k, ⟨hkK, hlnd⟩, hlr, hlk.symm⟩
        · rintro ⟨k, ⟨hkK, hkm⟩, hlr, hkl⟩
          have hrk : T'.Adj r k :=
            (mem_neighborFinset T' r k).mp (by rw [hnf]; exact Finset.mem_insert_of_mem hkK)
          have hl_leaf : l ∈ T'.leaves := by
            rw [mem_leaves_iff]; by_contra hne1
            have h1 := hT'.one_le_degree (by omega) l
            have hl_er : l ∈ T'.internalNodes.erase r :=
              Finset.mem_erase.mpr ⟨hlr, (hT'.mem_internalNodes_iff_two_le_degree (by omega)).mpr
                (by omega)⟩
            by_cases hlK : l ∈ K
            · have hrl : T'.Adj r l :=
                (mem_neighborFinset T' r l).mp (by rw [hnf]; exact Finset.mem_insert_of_mem hlK)
              exact not_adj_internal_of_adj_root hT' hrk hrl hkl.ne hkl
            · have hl_sec : l ∈ hT'.splitSide u_B r :=
                hrest_sec l (Finset.mem_sdiff.mpr ⟨hl_er, hlK⟩)
              have hk_sec : k ∈ hT'.splitSide r u_B := by
                rw [← hT'.compl_splitSide hru.symm, Set.mem_compl_iff]
                exact hK_not_sec k hkK
              have hkr := (Finset.mem_erase.mp (hK_sub hkK)).1
              exact hkr
                (hT'.eq_endpoints_of_adj_of_mem_splitSide hru.symm hkl.symm hl_sec hk_sec).2
          have hl_nsec : l ∉ hT'.sector r u_B := ((hpart.2.1 l hl_leaf k hkl.symm).1).mpr hkK
          rw [leafNeighborDeg_eq_of_adj (mem_leaves_iff.mp hl_leaf) hkl.symm]
          exact ⟨⟨hl_leaf, hl_nsec⟩, hkm⟩
      have hdisjK : Set.PairwiseDisjoint (K.filter fun k ↦ T'.degree k = m) fiberK := by
        intro k₁ hk₁ k₂ hk₂ hne
        simp only [Function.onFun, Finset.disjoint_left, fiberK, Finset.mem_erase,
          mem_neighborFinset]
        intro l ⟨hlr, hk₁l⟩ ⟨_, hk₂l⟩
        have hrk₁ : T'.Adj r k₁ := (mem_neighborFinset T' r k₁).mp
          (by rw [hnf]; exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hk₁).1)
        have hrk₂ : T'.Adj r k₂ := (mem_neighborFinset T' r k₂).mp
          (by rw [hnf]; exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hk₂).1)
        have hc₁ : hT'.IsChild r r k₁ := ⟨hrk₁, hT'.isAncestor_root r k₁⟩
        have hc₂ : hT'.IsChild r r k₂ := ⟨hrk₂, hT'.isAncestor_root r k₂⟩
        have hl₁ : hT'.IsChild r k₁ l := by
          rcases (hT'.adj_iff_isChild_or_isChild (o := r)).mp hk₁l with hc | hp
          · exact hc
          · exact (hlr (hp.unique_parent hc₁)).elim
        have hl₂ : hT'.IsChild r k₂ l := by
          rcases (hT'.adj_iff_isChild_or_isChild (o := r)).mp hk₂l with hc | hp
          · exact hc
          · exact (hlr (hp.unique_parent hc₂)).elim
        exact hne (hl₁.unique_parent hl₂)
      have hcnt_LT : (L_T.filter fun l ↦ leafNeighborDeg T' l = m).card = cs.count m * (m - 1) := by
        rw [hpartK, Finset.card_biUnion hdisjK]
        have hsum_k : ∑ k ∈ K.filter (fun k ↦ T'.degree k = m), (fiberK k).card =
            ∑ _k ∈ K.filter (fun k ↦ T'.degree k = m), (m - 1) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rcases Finset.mem_filter.mp hk with ⟨hkK, rfl⟩
          have hrk : r ∈ T'.neighborFinset k := (mem_neighborFinset T' k r).mpr
            ((mem_neighborFinset T' r k).mp
              (by rw [hnf]; exact Finset.mem_insert_of_mem hkK)).symm
          rw [Finset.card_erase_of_mem hrk, T'.card_neighborFinset_eq_degree]
        rw [hsum_k, Finset.sum_const, smul_eq_mul, ← altGraftCount_map_eq_filter_card, hK_map,
          Multiset.coe_count]
      let fiberG : Fin (min (q - 1) cs.length) →
          Finset (W ⊕ {y : AltGreedyStarVert (q - 1) cs // y ≠ r₀}) := fun i ↦
        Finset.univ.image fun j : Fin (cs.getD i.1 0 - 1) ↦ toRG ⟨i, j⟩
      have hpartG : R_G.filter (fun z ↦ leafNeighborDeg G z = m) =
          ((Finset.univ : Finset (Fin (min (q - 1) cs.length))).filter
            fun i ↦ cs.getD i.1 0 = m).biUnion fiberG := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, fiberG,
          Finset.mem_image]
        constructor
        · rintro ⟨hzR, hzm⟩
          rw [hR_G_eq, Finset.mem_image] at hzR
          obtain ⟨⟨i, j⟩, -, rfl⟩ := hzR
          rw [hp_nd_G] at hzm
          exact ⟨i, hzm, j, rfl⟩
        · rintro ⟨i, him, j, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [hR_G_eq]; exact Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩
          · rw [hp_nd_G, him]
      have hdisjG : Set.PairwiseDisjoint
          ((Finset.univ : Finset (Fin (min (q - 1) cs.length))).filter
            fun i ↦ cs.getD i.1 0 = m) fiberG := by
        intro i₁ _ i₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, fiberG, Finset.mem_image, Finset.mem_univ,
          true_and]
        rintro z ⟨j₁, rfl⟩ ⟨j₂, hj₂⟩
        have heq := htoRG_inj hj₂
        exact hne (congrArg Sigma.fst heq).symm
      have hcnt_idx : ((Finset.univ : Finset (Fin (min (q - 1) cs.length))).filter
          fun i ↦ cs.getD i.1 0 = m).card = cs.count m := by
        let e : Fin (min (q - 1) cs.length) ≃ Fin cs.length := finCongr (by omega)
        have heq_f : ((Finset.univ : Finset (Fin (min (q - 1) cs.length))).filter
            fun i ↦ cs.getD i.1 0 = m).card =
            ((Finset.univ : Finset (Fin cs.length)).filter fun j ↦ cs[j.1] = m).card := by
          refine Finset.card_equiv e fun i ↦ ?_
          have hi : i.1 < cs.length := by omega
          simp [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rw [heq_f, ← altGraftCount_map_eq_filter_card, Fin.univ_val_map, List.ofFn_getElem,
          Multiset.coe_count]
      have hcnt_RG : (R_G.filter fun z ↦ leafNeighborDeg G z = m).card = cs.count m * (m - 1) := by
        rw [hpartG, Finset.card_biUnion hdisjG]
        have hsum_i : ∑ i ∈ (Finset.univ : Finset (Fin (min (q - 1) cs.length))).filter
            (fun i ↦ cs.getD i.1 0 = m), (fiberG i).card =
            ∑ _i ∈ (Finset.univ : Finset (Fin (min (q - 1) cs.length))).filter
              (fun i ↦ cs.getD i.1 0 = m), (m - 1) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : cs.getD i.1 0 = m := (Finset.mem_filter.mp hi).2
          have hinj_j : Function.Injective fun j : Fin (cs.getD i.1 0 - 1) ↦ toRG ⟨i, j⟩ := by
            intro j₁ j₂ h
            have h1 := htoRG_inj h
            cases h1; rfl
          rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin, him]
        rw [hsum_i, Finset.sum_const, smul_eq_mul, hcnt_idx]
      rw [hcnt_RG, hcnt_LT]
    · rw [Multiset.map_map, Multiset.map_map]
      exact hw_G_R
    · intro p hp q' hq' hlt
      obtain ⟨l₁, hl₁, rfl⟩ := Multiset.mem_map.mp hp
      obtain ⟨l₂, hl₂, rfl⟩ := Multiset.mem_map.mp hq'
      exact hanti_G l₁ hl₁ l₂ hl₂ hlt
    · intro p hp q' hq' hlt
      obtain ⟨l₁, hl₁, rfl⟩ := Multiset.mem_map.mp hp
      obtain ⟨l₂, hl₂, rfl⟩ := Multiset.mem_map.mp hq'
      have h1 := Finset.mem_filter.mp hl₁
      have h2 := Finset.mem_filter.mp hl₂
      exact hanti l₁ h1.1 h1.2 l₂ h2.1 h2.2 hlt
  have hleaf_eq : ∑ l ∈ R_G, f (leafNeighborDeg G l) (w_G l) =
      ∑ l ∈ L_T, f (leafNeighborDeg T' l) (w l) := by
    have h1 : R_G.val.map (fun l ↦ f (leafNeighborDeg G l) (w_G l)) =
        (R_G.val.map fun l ↦ (leafNeighborDeg G l, w_G l)).map
          (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
      rw [Multiset.map_map]; rfl
    have h2 : L_T.val.map (fun l ↦ f (leafNeighborDeg T' l) (w l)) =
        (L_T.val.map fun l ↦ (leafNeighborDeg T' l, w l)).map
          (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
      rw [Multiset.map_map]; rfl
    rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum, h1, h2, hM_eq]
  have hT₀_sum :
      T₀.symEdgeWeightSum (fun x y ↦ f (w_G (graftEmb v r₀ x)) (w_G (graftEmb v r₀ y)))
          (fun _ _ ↦ hf.symm _ _) =
        ∑ k ∈ K, f q (T'.degree k) + ∑ l ∈ R_G, f (leafNeighborDeg G l) (w_G l) := by
    let g₀ : Sym2 (AltGreedyStarVert (q - 1) cs) → ℝ := Sym2.lift
      ⟨fun x y ↦ f (w_G (graftEmb v r₀ x)) (w_G (graftEmb v r₀ y)), fun _ _ ↦ hf.symm _ _⟩
    have hsp := Finset.sum_filter_add_sum_filter_not T₀.edgeFinset (fun e ↦ r₀ ∈ e) g₀
    have hK_T₀ : ∑ e ∈ T₀.edgeFinset.filter (fun e ↦ r₀ ∈ e), g₀ e =
        ∑ k ∈ K, f q (T'.degree k) := by
      have h1 : ∑ e ∈ T₀.edgeFinset.filter (fun e ↦ r₀ ∈ e), g₀ e =
          ∑ i : Fin (q - 1), f q (cs.getD i.1 0) := by
        refine (Finset.sum_bij (fun i _ ↦ s(r₀, some (.inl i))) (fun i _ ↦ ?_)
          (fun i₁ _ i₂ _ h ↦ ?_) (fun e he ↦ ?_) (fun i _ ↦ ?_)).symm
        · refine Finset.mem_filter.mpr ⟨T₀.mem_edgeFinset.mpr ?_, Sym2.mem_mk_left _ _⟩
          rw [hr₀_eq]; exact altGreedyStar_adj_none_inl (q - 1) cs i
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Sum.inl.inj (Option.some.inj h2)
          · cases (hr₀_eq ▸ h1)
        · rcases Finset.mem_filter.mp he with ⟨heE, hr₀m⟩
          induction e using Sym2.ind with | _ a b =>
          have hab : T₀.Adj a b := T₀.mem_edgeFinset.mp heE
          rcases Sym2.mem_iff.mp hr₀m with rfl | rfl
          · rw [hr₀_eq] at hab
            rcases b with _ | (i | p)
            · exact hab.elim
            · exact ⟨i, Finset.mem_univ _, by rw [hr₀_eq]⟩
            · exact hab.elim
          · rw [hr₀_eq] at hab
            rcases a with _ | (i | p)
            · exact hab.elim
            · exact ⟨i, Finset.mem_univ _, by rw [Sym2.eq_swap, hr₀_eq]⟩
            · exact hab.elim
        · change f q (cs.getD i.1 0) = f (w_G (graftEmb v r₀ r₀))
            (w_G (graftEmb v r₀ (some (.inl i))))
          have hne_i : (some (.inl i) : AltGreedyStarVert (q - 1) cs) ≠ r₀ := by simp [hr₀_eq]
          have hilt : i.1 < min (q - 1) cs.length := by rw [hmin]; exact i.2
          have hge2 : 2 ≤ cs.getD i.1 0 := by
            have hi_cs : i.1 < cs.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_cs]
            exact hcs2 _ (List.getElem_mem hi_cs)
          have hdeg_i : G.degree (.inr ⟨some (.inl i), hne_i⟩) = cs.getD i.1 0 := by
            rw [hG_deg_inr, degree_altGreedyStar_inl (q - 1) cs hcs2 i]
            split_ifs
            rfl
          rw [graftEmb_self, graftEmb_of_ne v hne_i, hw_G_inl v, hw_S'_v,
            hw_G_int _ (hdeg_i ▸ hge2), hdeg_i]
      have h2 : ∑ i : Fin (q - 1), f q (cs.getD i.1 0) = ∑ k ∈ K, f q (T'.degree k) := by
        let e : Fin (q - 1) ≃ Fin cs.length := finCongr hcs_len.symm
        rw [Fintype.sum_equiv e _ (fun j ↦ f q cs[j.1]) fun i ↦ by
          have hi : i.1 < cs.length := by omega
          simp [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]]
        have hmap_cs : (Finset.univ : Finset (Fin cs.length)).val.map
            (fun j : Fin cs.length ↦ cs[j.1]) = ↑cs := by
          rw [Fin.univ_val_map, List.ofFn_getElem]
        have hmap_lhs : (Finset.univ : Finset (Fin cs.length)).val.map
            (fun j : Fin cs.length ↦ f q cs[j.1]) = (cs : Multiset ℕ).map (f q) := by
          rw [← hmap_cs, Multiset.map_map]; rfl
        have hmap_rhs : K.val.map (fun k ↦ f q (T'.degree k)) = (cs : Multiset ℕ).map (f q) := by
          rw [← hK_map, Multiset.map_map]; rfl
        simp only [Finset.sum_eq_multiset_sum]
        rw [hmap_lhs, hmap_rhs]
      exact h1.trans h2
    have hL_T₀ : ∑ e ∈ T₀.edgeFinset.filter (fun e ↦ r₀ ∉ e), g₀ e =
        ∑ l ∈ R_G, f (leafNeighborDeg G l) (w_G l) := by
      let toEdge : P_idx → Sym2 (AltGreedyStarVert (q - 1) cs) :=
        fun p ↦ s(some (.inl ⟨p.1.1, lt_of_lt_of_le p.1.2 (min_le_left _ _)⟩), some (.inr p))
      have h1 : ∑ e ∈ T₀.edgeFinset.filter (fun e ↦ r₀ ∉ e), g₀ e =
          ∑ p : P_idx, f (cs.getD p.1.1 0) (w_G (toRG p)) := by
        refine (Finset.sum_bij (fun p _ ↦ toEdge p) (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
          (fun e he ↦ ?_) (fun p _ ↦ ?_)).symm
        · refine Finset.mem_filter.mpr ⟨T₀.mem_edgeFinset.mpr ?_, ?_⟩
          · exact rfl
          · simp [toEdge, hr₀_eq]
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Sum.inr.inj (Option.some.inj h2)
          · cases h1
        · rcases Finset.mem_filter.mp he with ⟨heE, hr₀n⟩
          induction e using Sym2.ind with | _ a b =>
          have hab : T₀.Adj a b := T₀.mem_edgeFinset.mp heE
          rcases a with _ | (i | p) <;> rcases b with _ | (j | q')
          · exact hab.elim
          · exact (hr₀n (hr₀_eq ▸ Sym2.mem_mk_left _ _)).elim
          · exact hab.elim
          · exact (hr₀n (hr₀_eq ▸ Sym2.mem_mk_right _ _)).elim
          · exact hab.elim
          · refine ⟨q', Finset.mem_univ _, ?_⟩
            change i.1 = q'.1.1 at hab
            have hie : i = ⟨q'.1.1, lt_of_lt_of_le q'.1.2 (min_le_left _ _)⟩ := Fin.ext hab
            simp [toEdge, hie]
          · exact (hr₀n (hr₀_eq ▸ Sym2.mem_mk_right _ _)).elim
          · refine ⟨p, Finset.mem_univ _, ?_⟩
            change j.1 = p.1.1 at hab
            have hje : j = ⟨p.1.1, lt_of_lt_of_le p.1.2 (min_le_left _ _)⟩ := Fin.ext hab
            rw [Sym2.eq_swap]; simp [toEdge, hje]
          · exact hab.elim
        · change f (cs.getD p.1.1 0) (w_G (toRG p)) =
            f (w_G (graftEmb v r₀ (some (.inl ⟨p.1.1, _⟩))))
              (w_G (graftEmb v r₀ (some (.inr p))))
          have hne₁ : (some (.inl ⟨p.1.1, lt_of_lt_of_le p.1.2 (min_le_left _ _)⟩) :
              AltGreedyStarVert (q - 1) cs) ≠ r₀ := by simp [hr₀_eq]
          have hne₂ : (some (.inr p) : AltGreedyStarVert (q - 1) cs) ≠ r₀ := by simp [hr₀_eq]
          have hilt : p.1.1 < min (q - 1) cs.length := p.1.2
          have hge2 : 2 ≤ cs.getD p.1.1 0 := by
            have hi_cs : p.1.1 < cs.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_cs]
            exact hcs2 _ (List.getElem_mem hi_cs)
          have hdeg_p : G.degree (.inr ⟨some (.inl ⟨p.1.1,
              lt_of_lt_of_le p.1.2 (min_le_left _ _)⟩), hne₁⟩) = cs.getD p.1.1 0 := by
            rw [hG_deg_inr, degree_altGreedyStar_inl (q - 1) cs hcs2]
            split_ifs with h
            · rfl
            · exact (h hilt).elim
          have hdeg2 : 2 ≤ G.degree (.inr ⟨some (.inl ⟨p.1.1,
              lt_of_lt_of_le p.1.2 (min_le_left _ _)⟩), hne₁⟩) := hdeg_p.symm ▸ hge2
          rw [graftEmb_of_ne v hne₁, graftEmb_of_ne v hne₂, hw_G_int _ hdeg2, hdeg_p]
      have h2 : ∑ p : P_idx, f (cs.getD p.1.1 0) (w_G (toRG p)) =
          ∑ l ∈ R_G, f (leafNeighborDeg G l) (w_G l) := by
        refine Finset.sum_bij (fun p _ ↦ toRG p) (fun p _ ↦ by
          rw [hR_G_eq]; exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
          (fun _ _ _ _ h ↦ htoRG_inj h) (fun l hl ↦ by
            rw [hR_G_eq, Finset.mem_image] at hl
            obtain ⟨p, -, rfl⟩ := hl
            exact ⟨p, Finset.mem_univ _, rfl⟩)
          (fun p _ ↦ by rw [hp_nd_G])
      exact h1.trans h2
    rw [edgeWeightSum_def, ← hsp, hK_T₀, hL_T₀]
  have hS_eq : S.symEdgeWeightSum (fun a b ↦ f (w_G (.inl a)) (w_G (.inl b)))
      (fun _ _ ↦ hf.symm _ _) =
      S.symEdgeWeightSum (fun a b ↦ f (w_S' a) (w_S' b)) (fun _ _ ↦ hf.symm _ _) :=
    S.edgeWeightSum_congr _ _ fun a b _ ↦ by rw [hw_G_inl a, hw_G_inl b]
  refine ⟨w_G, hw_G_leaf, ?_⟩
  rw [edgeWeightSum_graftAtLeaf S v T₀ r₀ (fun a b ↦ f (w_G a) (w_G b)) (fun _ _ ↦ hf.symm _ _),
    hS_eq, hT₀_sum, hleaf_eq, add_assoc]

end LeafSwapAndRecombine

end SimpleGraph
