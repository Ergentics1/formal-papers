/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic

/-!
# Combinatorial Tools for Radius-Two Tree $\chi$-Boundedness

This module provides paper-independent, universe-polymorphic combinatorial primitives supporting
the unconditional standard-Lean-axiom proof of the Kierstead–Penrice theorem for universal
radius-two trees `SimpleGraph.radiusTwoTree`:

1. **Monotonicity and embedding construction for `radiusTwoTree`**:
   - `PaperLib.SimpleGraph.radiusTwoTree_isIndContained_of_le`: `T_{d₁, k₁} ⊴ T_{d₂, k₂}`
     whenever `d₁ ≤ d₂` and `k₁ ≤ k₂`.
   - `PaperLib.SimpleGraph.radiusTwoTree_isIndContained_of_finset_leaves`: builds an induced copy
     `radiusTwoTree d k ⊴ G` from a root `r`, `d` pairwise non-adjacent neighbors `c : Fin d → V`,
     and `d` pairwise disjoint, pairwise anticomplete independent leaf finsets
     `L : Fin d → Finset V` of cardinality at least `k`.
2. **Ramsey independent-set extraction and equipartite clique bounds**:
   - `PaperLib.SimpleGraph.exists_isNIndepSet_subset_of_cliqueFree`: extracts a `k`-element
     independent subset from any finset of size at least `(r + k - 2).choose (r - 1)` in a
     `K_r`-free graph.
   - `PaperLib.SimpleGraph.cliqueFree_mul_of_not_completeEquipartiteGraph`: excluding `K_{t, …, t}`
     (`p` parts) as a subgraph forces `G.CliqueFree (p * t)`.
3. **Bounded-out-degree degeneracy coloring and product coloring**:
   - `PaperLib.SimpleGraph.exists_cover_indep_of_rel_outDegree_le`,
     `PaperLib.SimpleGraph.exists_finset_indep_of_rel_outDegree_le`: any relation on a finset `I`
     with out-degree at most `d` covers `I` by `2 * d + 1` relation-independent subsets and yields
     a relation-independent subset of size at least `|I| / (2 * d + 1)`.
   - `PaperLib.SimpleGraph.Colorable.sup_mul`: product coloring for the supremum of two graphs on
     the same vertex set.

## Main results

- `PaperLib.SimpleGraph.radiusTwoTree_isIndContained_of_le`
- `PaperLib.SimpleGraph.radiusTwoTree_isIndContained_of_finset_leaves`
- `PaperLib.SimpleGraph.exists_isNIndepSet_subset_of_cliqueFree`
- `PaperLib.SimpleGraph.cliqueFree_mul_of_not_completeEquipartiteGraph`
- `PaperLib.SimpleGraph.exists_cover_indep_of_rel_outDegree_le`
- `PaperLib.SimpleGraph.exists_finset_indep_of_rel_outDegree_le`
- `PaperLib.SimpleGraph.Colorable.sup_mul`

## References

- H. A. Kierstead and S. G. Penrice, *Radius two trees specify $\chi$-bounded classes*,
  J. Combin. Theory Ser. B **60** (1994), 305–325.
- A. Scott and P. Seymour, *A survey of $\chi$-boundedness*,
  J. Graph Theory **95** (2020), 473–504.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section RadiusTwoTreeEmbedding

/-- Universal radius-two trees are monotone in both branching parameters under induced subgraph
containment. -/
theorem radiusTwoTree_isIndContained_of_le {d₁ d₂ k₁ k₂ : ℕ} (hd : d₁ ≤ d₂) (hk : k₁ ≤ k₂) :
    radiusTwoTree d₁ k₁ ⊴ radiusTwoTree d₂ k₂ := by
  let f : Option (Fin d₁ × Option (Fin k₁)) → Option (Fin d₂ × Option (Fin k₂))
    | none => none
    | some (i, x) => some (Fin.castLE hd i, x.map (Fin.castLE hk))
  have hf_inj : Function.Injective f := by
    rintro (_ | ⟨i₁, x₁⟩) (_ | ⟨i₂, x₂⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Option.some.injEq, Prod.mk.injEq] at h
      exact congrArg some (Prod.ext (Fin.castLE_injective hd h.1)
        (Option.map_injective (Fin.castLE_injective hk) h.2))
  refine ⟨⟨⟨f, hf_inj⟩, fun {u v} ↦ ?_⟩⟩
  rcases u with _ | ⟨i₁, _ | j₁⟩ <;> rcases v with _ | ⟨i₂, _ | j₂⟩ <;>
    simp [f, radiusTwoTree_adj_some_iff, starForest_adj, Fin.ext_iff]

/-- Construct an induced embedding `radiusTwoTree d k ⊴ G` from a root `r`, `d` pairwise
non-adjacent neighbors `c : Fin d → V`, and `d` pairwise disjoint, pairwise anticomplete
independent leaf finsets `L : Fin d → Finset V` of size at least `k`. -/
theorem radiusTwoTree_isIndContained_of_finset_leaves {V : Type*} {G : SimpleGraph V} {d k : ℕ}
    (r : V) (c : Fin d → V) (L : Fin d → Finset V)
    (hc_adj : ∀ i, G.Adj r (c i))
    (hc_inj : Function.Injective c)
    (hc_nonadj : ∀ i j, ¬ G.Adj (c i) (c j))
    (hL_card : ∀ i, k ≤ (L i).card)
    (hL_adj : ∀ i, ∀ u ∈ L i, G.Adj (c i) u)
    (hL_nonadj_r : ∀ i, ∀ u ∈ L i, u ≠ r ∧ ¬ G.Adj r u)
    (hL_nonadj_c : ∀ i i', i ≠ i' → ∀ u ∈ L i, u ≠ c i' ∧ ¬ G.Adj (c i') u)
    (hL_indep : ∀ i, G.IsIndepSet (L i : Set V))
    (hL_sep : ∀ i i', i ≠ i' → Disjoint (L i) (L i') ∧ ∀ u ∈ L i, ∀ v ∈ L i', ¬ G.Adj u v) :
    radiusTwoTree d k ⊴ G := by
  classical
  have hEmb : ∀ i : Fin d, Nonempty (Fin k ↪ L i) := fun i ↦
    Function.Embedding.nonempty_of_card_le (by simpa using hL_card i)
  let emb : ∀ i : Fin d, Fin k ↪ L i := fun i ↦ Classical.choice (hEmb i)
  let φ : Option (Fin d × Option (Fin k)) → V
    | none => r
    | some (i, none) => c i
    | some (i, some j) => (emb i j).1
  have hφ_inj : Function.Injective φ := by
    rintro (_ | ⟨i₁, _ | j₁⟩) (_ | ⟨i₂, _ | j₂⟩) h
    · rfl
    · exact ((hc_adj i₂).ne h).elim
    · exact ((hL_nonadj_r i₂ _ (emb i₂ j₂).2).1 h.symm).elim
    · exact ((hc_adj i₁).ne h.symm).elim
    · exact congrArg (fun i ↦ some (i, none)) (hc_inj h)
    · by_cases hi : i₁ = i₂
      · subst hi
        exact ((hL_adj i₁ _ (emb i₁ j₂).2).ne h).elim
      · exact ((hL_nonadj_c i₂ i₁ (Ne.symm hi) _ (emb i₂ j₂).2).1 h.symm).elim
    · exact ((hL_nonadj_r i₁ _ (emb i₁ j₁).2).1 h).elim
    · by_cases hi : i₁ = i₂
      · subst hi
        exact ((hL_adj i₁ _ (emb i₁ j₁).2).ne h.symm).elim
      · exact ((hL_nonadj_c i₁ i₂ hi _ (emb i₁ j₁).2).1 h).elim
    · by_cases hi : i₁ = i₂
      · subst hi
        have hj : j₁ = j₂ := (emb i₁).injective (Subtype.ext h)
        simp [hj]
      · dsimp [φ] at h
        exact (Finset.disjoint_left.mp (hL_sep i₁ i₂ hi).1 (emb i₁ j₁).2
          (h ▸ (emb i₂ j₂).2)).elim
  refine ⟨⟨⟨φ, hφ_inj⟩, fun {u v} ↦ ?_⟩⟩
  rcases u with _ | ⟨i₁, _ | j₁⟩ <;> rcases v with _ | ⟨i₂, _ | j₂⟩
  · simp [φ]
  · simp only [φ, radiusTwoTree_adj_none_some_none, iff_true]
    exact hc_adj i₂
  · simp only [φ, not_radiusTwoTree_adj_none_some_some, iff_false]
    exact (hL_nonadj_r i₂ _ (emb i₂ j₂).2).2
  · simp only [φ, radiusTwoTree_adj_some_none_none, iff_true]
    exact (hc_adj i₁).symm
  · simp only [φ, radiusTwoTree_adj_some_iff, starForest_adj, SimpleGraph.irrefl, and_false,
      iff_false]
    exact hc_nonadj i₁ i₂
  · simp only [φ, radiusTwoTree_adj_some_iff, starForest_adj, optionStarGraph_adj_none_some,
      and_true]
    constructor
    · intro hadj
      by_contra hne
      exact (hL_nonadj_c i₂ i₁ (Ne.symm hne) _ (emb i₂ j₂).2).2 hadj
    · rintro rfl
      exact hL_adj i₁ _ (emb i₁ j₂).2
  · simp only [φ, not_radiusTwoTree_adj_some_some_none, iff_false]
    exact fun hadj ↦ (hL_nonadj_r i₁ _ (emb i₁ j₁).2).2 hadj.symm
  · simp only [φ, radiusTwoTree_adj_some_iff, starForest_adj, optionStarGraph_adj_some_none,
      and_true]
    constructor
    · intro hadj
      by_contra hne
      exact (hL_nonadj_c i₁ i₂ hne _ (emb i₁ j₁).2).2 hadj.symm
    · rintro rfl
      exact (hL_adj i₁ _ (emb i₁ j₁).2).symm
  · simp only [φ, radiusTwoTree_adj_some_iff, starForest_adj, not_optionStarGraph_adj_some_some,
      and_false, iff_false]
    by_cases hi : i₁ = i₂
    · subst hi
      intro hadj
      exact hL_indep i₁ (emb i₁ j₁).2 (emb i₁ j₂).2 hadj.ne hadj
    · exact (hL_sep i₁ i₂ hi).2 _ (emb i₁ j₁).2 _ (emb i₂ j₂).2

end RadiusTwoTreeEmbedding

section RamseyAndEquipartite

/-- In a `K_r`-free graph `G`, any finset `S` of cardinality at least `(r + k - 2).choose (r - 1)`
contains an independent subset of cardinality `k`. -/
theorem exists_isNIndepSet_subset_of_cliqueFree {V : Type*} {G : SimpleGraph V} {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hcf : G.CliqueFree r) {S : Finset V}
    (hS : (r + k - 2).choose (r - 1) ≤ S.card) :
    ∃ B : Finset V, B ⊆ S ∧ G.IsNIndepSet k B := by
  have hS' : ((r - 1) + (k - 1)).choose (r - 1) ≤ S.card := by
    rwa [show (r - 1) + (k - 1) = r + k - 2 by omega]
  rcases G.exists_isNClique_or_isNIndepSet_of_choose_le (r - 1) (k - 1) S hS' with
    ⟨A, -, hA⟩ | ⟨B, hBS, hB⟩
  · exact False.elim (hcf A (Nat.sub_add_cancel hr ▸ hA))
  · exact ⟨B, hBS, Nat.sub_add_cancel hk ▸ hB⟩

/-- Excluding the complete `p`-partite equipartite graph `completeEquipartiteGraph p t` as a
subgraph implies `G.CliqueFree (p * t)`. -/
theorem cliqueFree_mul_of_not_completeEquipartiteGraph {V : Type*} {G : SimpleGraph V} {p t : ℕ}
    (hnot : ¬ (completeEquipartiteGraph p t ⊑ G)) : G.CliqueFree (p * t) := by
  classical
  intro s hs
  apply hnot
  obtain ⟨e⟩ : Nonempty ((Fin p × Fin t) ≃ s) := Fintype.card_eq.mp (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hs.2])
  refine ⟨⟨⟨fun x ↦ (e x).1, fun {x y} hxy ↦
    hs.1 (e x).2 (e y).2 (fun h ↦ hxy.ne (e.injective (Subtype.ext h)))⟩,
    fun x y hxy ↦ e.injective (Subtype.ext hxy)⟩⟩

end RamseyAndEquipartite

section DigraphAndProductColoring

/-- Any relation `R` on a finset `I` whose out-neighborhood inside `I` has cardinality at most `d`
at every element admits a cover of `I` by `2 * d + 1` relation-independent subsets. -/
theorem exists_cover_indep_of_rel_outDegree_le {ι : Type*} (I : Finset ι) (R : ι → ι → Prop)
    {d : ℕ} (hdeg : ∀ x ∈ I, {y ∈ (I : Set ι) | y ≠ x ∧ R x y}.ncard ≤ d) :
    ∃ P : Fin (2 * d + 1) → Finset ι,
      (∀ c, P c ⊆ I) ∧ (∀ x ∈ I, ∃ c, x ∈ P c) ∧
      (∀ c, ∀ x ∈ P c, ∀ y ∈ P c, x ≠ y → ¬ R x y) := by
  classical
  let H : SimpleGraph I :=
    { Adj x y := x ≠ y ∧ (R x.1 y.1 ∨ R y.1 x.1)
      symm := ⟨fun x y h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun x h ↦ h.1 rfl⟩ }
  have hsubdeg : H.IsSubgraphDegenerate (2 * d) := by
    intro S _ hSne
    have hSfin : S.Finite := Set.toFinite S
    let Sf : Finset I := hSfin.toFinset
    have hSf_ne : Sf.Nonempty := by
      obtain ⟨x, hx⟩ := hSne
      exact ⟨x, hSfin.mem_toFinset.mpr hx⟩
    have hsum_le : ∑ x ∈ Sf, (Sf.filter (fun y ↦ H.Adj x y)).card ≤ 2 * d * Sf.card := by
      have hdir : ∀ x ∈ Sf, (Sf.filter (fun y ↦ y ≠ x ∧ R x.1 y.1)).card ≤ d := by
        intro x _
        have hle : (Sf.filter (fun y ↦ y ≠ x ∧ R x.1 y.1)).card ≤
            ({y ∈ (I : Set ι) | y ≠ x.1 ∧ R x.1 y} : Set ι).ncard := by
          have hfin : ({y ∈ (I : Set ι) | y ≠ x.1 ∧ R x.1 y} : Set ι).Finite :=
            I.finite_toSet.subset fun _ hy ↦ hy.1
          rw [Set.ncard_eq_toFinset_card _ hfin]
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro y hy
            have hy' := Finset.mem_filter.mp hy
            exact hfin.mem_toFinset.mpr ⟨y.2, fun h ↦ hy'.2.1 (Subtype.ext h), hy'.2.2⟩
          · intro y₁ _ y₂ _ h
            exact Subtype.ext h
        exact hle.trans (hdeg x.1 x.2)
      have hsplit : ∑ x ∈ Sf, (Sf.filter (fun y ↦ H.Adj x y)).card ≤
          (∑ x ∈ Sf, (Sf.filter (fun y ↦ y ≠ x ∧ R x.1 y.1)).card) +
          (∑ x ∈ Sf, (Sf.filter (fun y ↦ y ≠ x ∧ R y.1 x.1)).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        calc (Sf.filter (fun y ↦ H.Adj x y)).card
            ≤ (Sf.filter (fun y ↦ y ≠ x ∧ R x.1 y.1) ∪
                Sf.filter (fun y ↦ y ≠ x ∧ R y.1 x.1)).card := by
              refine Finset.card_le_card fun y hy ↦ ?_
              rcases Finset.mem_filter.mp hy with ⟨hyS, hne, hR | hR⟩
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyS, hne.symm, hR⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyS, hne.symm, hR⟩)
          _ ≤ _ := Finset.card_union_le _ _
      have hswap : ∑ x ∈ Sf, (Sf.filter (fun y ↦ y ≠ x ∧ R y.1 x.1)).card =
          ∑ x ∈ Sf, (Sf.filter (fun y ↦ y ≠ x ∧ R x.1 y.1)).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : x ≠ y ∧ R y.1 x.1
        · have h' : y ≠ x ∧ R y.1 x.1 := ⟨h.1.symm, h.2⟩
          simp [h, h']
        · have h' : ¬ (y ≠ x ∧ R y.1 x.1) := fun h' ↦ h ⟨h'.1.symm, h'.2⟩
          simp [h, h']
      have hbound : ∑ x ∈ Sf, (Sf.filter (fun y ↦ y ≠ x ∧ R x.1 y.1)).card ≤ d * Sf.card := by
        calc ∑ x ∈ Sf, (Sf.filter (fun y ↦ y ≠ x ∧ R x.1 y.1)).card
            ≤ ∑ _x ∈ Sf, d := Finset.sum_le_sum hdir
          _ = d * Sf.card := by simp [Nat.mul_comm]
      nlinarith
    by_contra hall
    push Not at hall
    have hgt : ∀ x ∈ Sf, 2 * d + 1 ≤ (Sf.filter (fun y ↦ H.Adj x y)).card := by
      intro x hx
      have hxS : x ∈ S := hSfin.mem_toFinset.mp hx
      have hcard_eq : ({y ∈ S | H.Adj x y} : Set I).ncard =
          (Sf.filter (fun y ↦ H.Adj x y)).card := by
        have hset : ({y ∈ S | H.Adj x y} : Set I) = ((Sf.filter (fun y ↦ H.Adj x y) : Finset I) :
            Set I) := by
          ext y
          simp [Sf]
        rw [hset, Set.ncard_coe_finset]
      have hlt := hall x hxS
      omega
    have hlow : (2 * d + 1) * Sf.card ≤ ∑ x ∈ Sf, (Sf.filter (fun y ↦ H.Adj x y)).card := by
      calc (2 * d + 1) * Sf.card
          = ∑ _x ∈ Sf, (2 * d + 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ Sf, (Sf.filter (fun y ↦ H.Adj x y)).card := Finset.sum_le_sum hgt
    have hpos : 0 < Sf.card := hSf_ne.card_pos
    nlinarith
  obtain ⟨col⟩ := hsubdeg.colorable_of_finite
  refine ⟨fun c ↦ (Finset.univ.filter fun x : I ↦ col x = c).map (Function.Embedding.subtype _),
    ?_, ?_, ?_⟩
  · intro c x hx
    obtain ⟨⟨x, hxI⟩, -, rfl⟩ := Finset.mem_map.mp hx
    exact hxI
  · intro x hx
    refine ⟨col ⟨x, hx⟩, Finset.mem_map.mpr ⟨⟨x, hx⟩, by simp, rfl⟩⟩
  · intro c x hx y hy hxy hR
    obtain ⟨⟨x, hxI⟩, hxF, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨⟨y, hyI⟩, hyF, rfl⟩ := Finset.mem_map.mp hy
    have hcx : col ⟨x, hxI⟩ = c := (Finset.mem_filter.mp hxF).2
    have hcy : col ⟨y, hyI⟩ = c := (Finset.mem_filter.mp hyF).2
    have hadj : H.Adj ⟨x, hxI⟩ ⟨y, hyI⟩ := ⟨fun h ↦ hxy (congrArg Subtype.val h), Or.inl hR⟩
    exact col.valid hadj (hcx.trans hcy.symm)

/-- Any relation `R` on a finset `I` with out-degree at most `d` inside `I` admits a
relation-independent subset `J ⊆ I` with `I.card ≤ (2 * d + 1) * J.card`. -/
theorem exists_finset_indep_of_rel_outDegree_le {ι : Type*} (I : Finset ι) (R : ι → ι → Prop)
    {d : ℕ} (hdeg : ∀ x ∈ I, {y ∈ (I : Set ι) | y ≠ x ∧ R x y}.ncard ≤ d) :
    ∃ J : Finset ι, J ⊆ I ∧ I.card ≤ (2 * d + 1) * J.card ∧
      ∀ x ∈ J, ∀ y ∈ J, x ≠ y → ¬ R x y := by
  classical
  obtain ⟨P, hPsub, hPcov, hPind⟩ := exists_cover_indep_of_rel_outDegree_le I R hdeg
  have hsum : I.card ≤ ∑ c : Fin (2 * d + 1), (P c).card := by
    calc I.card ≤ (Finset.univ.biUnion P).card :=
          Finset.card_le_card fun x hx ↦ Finset.mem_biUnion.mpr (by
            obtain ⟨c, hc⟩ := hPcov x hx
            exact ⟨c, Finset.mem_univ c, hc⟩)
      _ ≤ ∑ c : Fin (2 * d + 1), (P c).card := Finset.card_biUnion_le
  have hne : (Finset.univ : Finset (Fin (2 * d + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨c, -, hcmax⟩ := Finset.exists_max_image Finset.univ (fun c ↦ (P c).card) hne
  refine ⟨P c, hPsub c, ?_, hPind c⟩
  calc I.card ≤ ∑ c' : Fin (2 * d + 1), (P c').card := hsum
    _ ≤ ∑ _c' : Fin (2 * d + 1), (P c).card :=
        Finset.sum_le_sum fun c' _ ↦ hcmax c' (Finset.mem_univ _)
    _ = (2 * d + 1) * (P c).card := by simp

/-- Product coloring: if `G₁` is `c₁`-colorable and `G₂` is `c₂`-colorable on the same vertex set,
then `G₁ ⊔ G₂` is `(c₁ * c₂)`-colorable. -/
theorem Colorable.sup_mul {V : Type*} {G₁ G₂ : SimpleGraph V} {c₁ c₂ : ℕ}
    (h₁ : G₁.Colorable c₁) (h₂ : G₂.Colorable c₂) : (G₁ ⊔ G₂).Colorable (c₁ * c₂) := by
  obtain ⟨col₁⟩ := h₁
  obtain ⟨col₂⟩ := h₂
  let col : (G₁ ⊔ G₂).Coloring (Fin c₁ × Fin c₂) :=
    Coloring.mk (fun v ↦ (col₁ v, col₂ v)) fun {u v} hadj hpair ↦ by
      rcases hadj with h | h
      · exact col₁.valid h (congrArg Prod.fst hpair)
      · exact col₂.valid h (congrArg Prod.snd hpair)
  simpa [Fintype.card_prod] using col.colorable

end DigraphAndProductColoring

end PaperLib.SimpleGraph
