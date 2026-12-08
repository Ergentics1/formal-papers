module

public import PaperLib.Combinatorics.Domination.EternalDomination
public import PaperLib.Combinatorics.Domination.Product
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Secure, Eternal, and Foolproof Eternal Domination in Simple Graphs

Foundational combinatorics for single-edge vertex-set reconfiguration (token sliding),
connected-graph pebble-sliding reachability, adjacent dominating sets, secure domination
$\gamma_s(G)$, set-based eternal domination $\gamma_\infty(G)$ bridged to canonical
`SimpleGraph.eternalDominationNumber`, and foolproof eternal domination $\gamma_{\mathrm{fp}}(G)$
on canonical Mathlib `SimpleGraph` carriers. The set-based API (`IsSetEternalDominatingFamily`,
`IsSetEternalDominatingSet`) works over arbitrary `Set V` subsets without requiring `[Fintype V]`
on the family predicate, and coincides on finite subsets
(`isSetEternalDominatingSet_coe_iff_isEternalDominatingSet`) with
`SimpleGraph.IsEternalDominatingSet` and `SimpleGraph.eternalDominationNumber` from
`PaperLib.Combinatorics.Domination.EternalDomination`.

## Main declarations

- **Single-edge token moves and pebble sliding**: `SimpleGraph.AdjacentSets`,
  `SimpleGraph.adjacentSets_def`, `SimpleGraph.adjacentSets_iff`, `SimpleGraph.AdjacentSets.symm`,
  `SimpleGraph.AdjacentSets.irrefl`, `SimpleGraph.adjacentSets_coe_iff`,
  `SimpleGraph.AdjacentSets.card_eq`, `SimpleGraph.Iso.adjacentSets_image_iff`,
  `SimpleGraph.adjacentSets_sum_iff`, `SimpleGraph.adjacentSets_sigmaGraph_iff`,
  `SimpleGraph.Preconnected.reflTransGen_adjacentSets_of_card_eq`,
  `SimpleGraph.Connected.reflTransGen_adjacentSets_of_card_eq`.
- **Adjacent dominating sets**: `SimpleGraph.AdjacentDominatingSets`,
  `SimpleGraph.adjacentDominatingSets_def`, `SimpleGraph.adjacentDominatingSets_iff`,
  `SimpleGraph.AdjacentDominatingSets.symm`, `SimpleGraph.AdjacentDominatingSets.irrefl`,
  `SimpleGraph.AdjacentDominatingSets.card_eq`,
  `SimpleGraph.Iso.adjacentDominatingSets_image_iff`,
  `SimpleGraph.adjacentDominatingSets_sum_iff`,
  `SimpleGraph.adjacentDominatingSets_sigmaGraph_iff`.
- **Secure domination**: `SimpleGraph.IsGuardSecureDominatingSet`,
  `SimpleGraph.isGuardSecureDominatingSet_def`, `SimpleGraph.isGuardSecureDominatingSet_iff`,
  `SimpleGraph.isGuardSecureDominatingSet_coe_iff`,
  `SimpleGraph.decidableIsGuardSecureDominatingSetCoe`,
  `SimpleGraph.isGuardSecureDominatingSet_univ`, `SimpleGraph.isGuardSecureDominatingSet_empty_iff`,
  `SimpleGraph.Iso.isGuardSecureDominatingSet_image_iff`, `SimpleGraph.guardSecureDominationNumber`,
  `SimpleGraph.exists_isGuardSecureDominatingSet_card_eq_guardSecureDominationNumber`,
  `SimpleGraph.guardSecureDominationNumber_le_of_isGuardSecureDominatingSet`,
  `SimpleGraph.dominationNumber_le_guardSecureDominationNumber`,
  `SimpleGraph.guardSecureDominationNumber_le_card`,
  `SimpleGraph.one_le_guardSecureDominationNumber_of_nonempty`,
  `SimpleGraph.guardSecureDominationNumber_of_isEmpty`,
  `SimpleGraph.guardSecureDominationNumber_eq_zero_iff`,
  `SimpleGraph.Iso.guardSecureDominationNumber_eq`.
- **Set-based eternal domination and canonical bridge**:
  `SimpleGraph.IsSetEternalDominatingFamily`, `SimpleGraph.IsSetEternalDominatingSet`,
  `SimpleGraph.IsSetEternalDominatingSet.isGuardSecureDominatingSet`,
  `SimpleGraph.isSetEternalDominatingSet_univ`, `SimpleGraph.isSetEternalDominatingSet_empty_iff`,
  `SimpleGraph.Iso.isSetEternalDominatingFamily_image_iff`,
  `SimpleGraph.Iso.isSetEternalDominatingSet_image_iff`,
  `SimpleGraph.isSetEternalDominatingSet_coe_iff_isEternalDominatingSet`,
  `SimpleGraph.eternalDominationNumber_eq_sInf_isSetEternalDominatingSet`,
  `SimpleGraph.exists_isSetEternalDominatingSet_card_eq_eternalDominationNumber`,
  `SimpleGraph.eternalDominationNumber_le_of_isSetEternalDominatingSet`,
  `SimpleGraph.guardSecureDominationNumber_le_eternalDominationNumber`,
  `SimpleGraph.dominationNumber_le_eternalDominationNumber`,
  `SimpleGraph.IsSetEternalDominatingFamily.exists_superset_of_isIndepSet`,
  `SimpleGraph.IsIndepSet.card_le_eternalDominationNumber`,
  `SimpleGraph.eternalDominationNumber_le_of_clique_cover`,
  `SimpleGraph.eternalDominationNumber_le_of_colorable_compl`,
  `SimpleGraph.isSetEternalDominatingSet_sum_iff`, `SimpleGraph.eternalDominationNumber_sum`,
  `SimpleGraph.isSetEternalDominatingSet_sigmaGraph_iff`,
  `SimpleGraph.eternalDominationNumber_sigmaGraph`,
  `SimpleGraph.eternalDominationNumber_eq_sum_connectedComponents`.
- **Foolproof eternal domination**: `SimpleGraph.IsFoolproofEternalDominatingFamily`,
  `SimpleGraph.IsFoolproofEternalDominatingFamily.isSetEternalDominatingFamily`,
  `SimpleGraph.IsFoolproofEternalDominatingSet`, `SimpleGraph.foolproofEternalDominationNumber`,
  `SimpleGraph.eternalDominationNumber_le_foolproofEternalDominationNumber`,
  `SimpleGraph.Iso.foolproofEternalDominationNumber_eq`,
  `SimpleGraph.isDominatingSet_of_card_sub_minDegree_le`,
  `SimpleGraph.foolproofEternalDominationNumber_le_card_sub_minDegree`.
- **Benchmark witnesses**: `SimpleGraph.guardSecureDominationNumber_top`,
  `SimpleGraph.foolproofEternalDominationNumber_top`, `SimpleGraph.guardSecureDominationNumber_bot`,
  `SimpleGraph.foolproofEternalDominationNumber_bot`,
  `SimpleGraph.eternalDominationNumber_pathGraph_four`,
  `SimpleGraph.foolproofEternalDominationNumber_pathGraph_four`,
  `SimpleGraph.eternalDominationNumber_lt_foolproofEternalDominationNumber_pathGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Single-Edge Token Moves and Connected Pebble Sliding -/

section TokenMoves

variable {V W : Type*}

/-- Two vertex subsets `S` and `S'` of `G` are **single-edge adjacent** (related by a single token
slide) if `S'` is obtained from `S` by moving one vertex `v ∈ S` across an edge of `G` to `v' ∉ S`.
-/
def AdjacentSets (G : SimpleGraph V) (S S' : Set V) : Prop :=
  ∃ v ∈ S, ∃ v' ∉ S, G.Adj v v' ∧ S' = insert v' (S \ {v})

theorem adjacentSets_def (G : SimpleGraph V) (S S' : Set V) :
    G.AdjacentSets S S' = (∃ v ∈ S, ∃ v' ∉ S, G.Adj v v' ∧ S' = insert v' (S \ {v})) := rfl

@[grind =]
theorem adjacentSets_iff (G : SimpleGraph V) (S S' : Set V) :
    G.AdjacentSets S S' ↔ ∃ v ∈ S, ∃ v' ∉ S, G.Adj v v' ∧ S' = insert v' (S \ {v}) := Iff.rfl

/-- Single-edge adjacent vertex sets are distinct. -/
theorem AdjacentSets.ne {G : SimpleGraph V} {S S' : Set V} (h : G.AdjacentSets S S') : S ≠ S' := by
  rintro rfl; obtain ⟨_, _, v', hv', _, heq⟩ := h; exact hv' (heq.symm ▸ Set.mem_insert v' _)

/-- Single-edge adjacency of vertex subsets is symmetric. -/
@[symm]
theorem AdjacentSets.symm {G : SimpleGraph V} {S S' : Set V} (h : G.AdjacentSets S S') :
    G.AdjacentSets S' S := by
  obtain ⟨v, hv, v', hv', hadj, rfl⟩ := h
  refine ⟨v', Set.mem_insert v' _, v, ?_, hadj.symm, ?_⟩
  · rintro (rfl | ⟨_, hne⟩)
    · exact hv' hv
    · exact hne rfl
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hxv : x = v
    · subst hxv; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hv⟩
    · by_cases hxv' : x = v'
      · subst hxv'; simp [hv', hxv]
      · simp [hxv, hxv']

/-- Symmetry equivalence for `SimpleGraph.AdjacentSets`. -/
theorem adjacentSets_comm (G : SimpleGraph V) (S S' : Set V) :
    G.AdjacentSets S S' ↔ G.AdjacentSets S' S :=
  ⟨AdjacentSets.symm, AdjacentSets.symm⟩

@[simp]
theorem AdjacentSets.irrefl {G : SimpleGraph V} {S : Set V} : ¬ G.AdjacentSets S S :=
  fun h ↦ h.ne rfl

/-- Finset characterization of single-edge adjacency via `Finset.erase` and `insert`. -/
theorem adjacentSets_coe_iff [DecidableEq V] (G : SimpleGraph V) (S S' : Finset V) :
    G.AdjacentSets (S : Set V) (S' : Set V) ↔
      ∃ v ∈ S, ∃ v' ∉ S, G.Adj v v' ∧ S' = insert v' (S.erase v) := by
  rw [adjacentSets_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦
    exists_congr fun v' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← Finset.coe_inj, Finset.coe_insert, Finset.coe_erase]

/-- Single-edge token slides preserve finite subset cardinality. -/
theorem AdjacentSets.card_eq {G : SimpleGraph V} {S S' : Finset V}
    (h : G.AdjacentSets (S : Set V) (S' : Set V)) : S.card = S'.card := by
  classical
  obtain ⟨v, hv, v', hv', _, rfl⟩ := (G.adjacentSets_coe_iff S S').mp h
  have hv'e : v' ∉ S.erase v := fun hm ↦ hv' (Finset.mem_of_mem_erase hm)
  rw [Finset.card_insert_of_notMem hv'e, Finset.card_erase_of_mem hv,
    Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨v, hv⟩)]

private lemma adjacentSets_image_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S S' : Set V} (h : G.AdjacentSets S S') : H.AdjacentSets (e '' S) (e '' S') := by
  obtain ⟨v, hv, v', hv', hadj, rfl⟩ := h
  refine ⟨e v, ⟨v, hv, rfl⟩, e v', fun ⟨u, hu, heq⟩ ↦ hv' (e.injective heq ▸ hu),
    e.map_adj_iff.mpr hadj, ?_⟩
  rw [Set.image_insert_eq, Set.image_sdiff e.injective, Set.image_singleton]

/-- Graph isomorphisms preserve and reflect single-edge set adjacency. -/
theorem Iso.adjacentSets_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S S' : Set V) : H.AdjacentSets (e '' S) (e '' S') ↔ G.AdjacentSets S S' := by
  refine ⟨fun h ↦ ?_, adjacentSets_image_imp e⟩
  have hS : e.symm '' (e '' S) = S := by ext x; simp [e.symm_apply_apply]
  have hS' : e.symm '' (e '' S') = S' := by ext x; simp [e.symm_apply_apply]
  simpa [hS, hS'] using adjacentSets_image_imp e.symm h

/-- Single-edge moves on `G ⊕g H` act on one summand while fixing the other. -/
theorem adjacentSets_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (S S' : Set (V ⊕ W)) :
    (G ⊕g H).AdjacentSets S S' ↔
      (G.AdjacentSets (Sum.inl ⁻¹' S) (Sum.inl ⁻¹' S') ∧ Sum.inr ⁻¹' S = Sum.inr ⁻¹' S') ∨
        (Sum.inl ⁻¹' S = Sum.inl ⁻¹' S' ∧ H.AdjacentSets (Sum.inr ⁻¹' S) (Sum.inr ⁻¹' S')) := by
  constructor
  · rintro ⟨v, hv, v', hv', hadj, rfl⟩
    rcases v with u | w <;> rcases v' with u' | w'
    · refine Or.inl ⟨⟨u, hv, u', hv', sum_adj_inl.mp hadj, ?_⟩, ?_⟩ <;> ext <;> simp
    · simp at hadj
    · simp at hadj
    · refine Or.inr ⟨?_, ⟨w, hv, w', hv', sum_adj_inr.mp hadj, ?_⟩⟩ <;> ext <;> simp
  · rintro (⟨⟨u, hu, u', hu', hadj, heqL⟩, heqR⟩ | ⟨heqL, ⟨w, hw, w', hw', hadj, heqR⟩⟩)
    · refine ⟨.inl u, hu, .inl u', hu', sum_adj_inl.mpr hadj, ?_⟩
      ext (a | b)
      · change a ∈ Sum.inl ⁻¹' S' ↔ _; rw [heqL]; simp
      · change b ∈ Sum.inr ⁻¹' S' ↔ _; rw [← heqR]; simp
    · refine ⟨.inr w, hw, .inr w', hw', sum_adj_inr.mpr hadj, ?_⟩
      ext (a | b)
      · change a ∈ Sum.inl ⁻¹' S' ↔ _; rw [← heqL]; simp
      · change b ∈ Sum.inr ⁻¹' S' ↔ _; rw [heqR]; simp

/-- Single-edge moves on `sigmaGraph G` act in one fiber `i` while fixing all fibers `j ≠ i`. -/
theorem adjacentSets_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S S' : Set (Σ i, W i)) :
    (sigmaGraph G).AdjacentSets S S' ↔
      ∃ i, (G i).AdjacentSets (Sigma.mk i ⁻¹' S) (Sigma.mk i ⁻¹' S') ∧
        ∀ j, j ≠ i → Sigma.mk j ⁻¹' S = Sigma.mk j ⁻¹' S' := by
  constructor
  · rintro ⟨⟨i, u⟩, hu, ⟨i', u'⟩, hu', hadj, rfl⟩
    obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G u u').mp hadj
    exact ⟨i, ⟨u, hu, u', hu', hadj', by ext a; simp⟩, fun j hj ↦ by ext b; simp [hj]⟩
  · rintro ⟨i, ⟨u, hu, u', hu', hadj, heqi⟩, hother⟩
    refine ⟨⟨i, u⟩, hu, ⟨i, u'⟩, hu', ⟨rfl, hadj⟩, ?_⟩
    ext ⟨j, w⟩
    by_cases hji : j = i
    · subst hji; change w ∈ Sigma.mk j ⁻¹' S' ↔ _; rw [heqi]; simp
    · change w ∈ Sigma.mk j ⁻¹' S' ↔ _; rw [← hother j hji]; simp [hji]

private lemma slide_path_suffix [DecidableEq V] {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) :
    ∀ (d i : ℕ), i + d = p.length → ∀ (C : Finset V), p.getVert i ∈ C →
      (∀ j, i < j → j ≤ p.length → p.getVert j ∉ C) →
      Relation.ReflTransGen (fun X Y : Finset V ↦ G.AdjacentSets (X : Set V) (Y : Set V)) C
        (insert y (C.erase (p.getVert i)))
  | 0, i, hi, C, hmem, _ => by
      obtain rfl : i = p.length := by omega
      rw [p.getVert_length] at hmem ⊢
      rw [Finset.insert_erase hmem]
  | d + 1, i, hi, C, hmem, hnot => by
      have hilt : i < p.length := by omega
      set u := p.getVert i
      set v := p.getVert (i + 1)
      have hvnot : v ∉ C := hnot (i + 1) (by omega) (by omega)
      let C' : Finset V := insert v (C.erase u)
      have hstep : G.AdjacentSets (C : Set V) (C' : Set V) :=
        (G.adjacentSets_coe_iff C C').mpr ⟨u, hmem, v, hvnot, p.adj_getVert_succ hilt, rfl⟩
      have hnot' : ∀ j, i + 1 < j → j ≤ p.length → p.getVert j ∉ C' := by
        intro j hjlt hjle hm
        rcases Finset.mem_insert.mp hm with heq | hm'
        · have : j = i + 1 := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) heq
          omega
        · exact hnot j (by omega) hjle (Finset.mem_of_mem_erase hm')
      have ih := slide_path_suffix hp d (i + 1) (by omega) C' (Finset.mem_insert_self v _) hnot'
      rw [Finset.erase_insert fun hm ↦ hvnot (Finset.mem_of_mem_erase hm)] at ih
      exact Relation.ReflTransGen.head hstep ih

private lemma slide_along_path [DecidableEq V] {G : SimpleGraph V} (n : ℕ) :
    ∀ (x y : V) (p : G.Walk x y), p.IsPath → p.length = n →
      ∀ (C : Finset V), x ∈ C → y ∉ C →
      Relation.ReflTransGen (fun X Y : Finset V ↦ G.AdjacentSets (X : Set V) (Y : Set V)) C
        (insert y (C.erase x)) :=
  Nat.strongRecOn n fun len ih x y p hp hlen C hx hy ↦ by
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  have hpos : 0 < p.length := by
    by_contra h0
    have hl0 : p.length = 0 := by omega
    exact hxy (by simpa [hl0] using p.getVert_length)
  let Sidx := (Finset.range p.length).filter fun k ↦ p.getVert k ∈ C
  have h0mem : 0 ∈ Sidx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, by simpa using hx⟩
  let i := Sidx.max' ⟨0, h0mem⟩
  have hiS : i ∈ Sidx := Finset.max'_mem Sidx ⟨0, h0mem⟩
  have hilt : i < p.length := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
  have hiC : p.getVert i ∈ C := (Finset.mem_filter.mp hiS).2
  have hnot : ∀ j, i < j → j ≤ p.length → p.getVert j ∉ C := by
    intro j hjlt hjle hjC
    rcases eq_or_lt_of_le hjle with rfl | hjlt'
    · exact hy (by simpa using hjC)
    · have : j ≤ i :=
        Finset.le_max' Sidx j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt', hjC⟩)
      omega
  set u := p.getVert i
  let C₁ : Finset V := insert y (C.erase u)
  have h₁ := slide_path_suffix hp (p.length - i) i (by omega) C hiC hnot
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  · simpa [C₁, u, hi0] using h₁
  · have huy : u ≠ y := fun heq ↦ by
      have : i = p.length := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]) (heq.trans p.getVert_length.symm)
      omega
    have hxu : x ≠ u := fun heq ↦ by
      have : 0 = i := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) (p.getVert_zero.trans heq)
      omega
    have hu_supp : u ∈ p.support := p.getVert_mem_support i
    let q := p.takeUntil u hu_supp
    have hq_lt : q.length < len := hlen ▸ p.length_takeUntil_lt_length hu_supp huy
    have hxC₁ : x ∈ C₁ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, hx⟩)
    have huC₁ : u ∉ C₁ := by
      simp only [C₁, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨huy, fun hne ↦ absurd rfl hne⟩
    have h₂ := ih q.length hq_lt x u q (hp.takeUntil hu_supp) rfl C₁ hxC₁ huC₁
    have heq : insert u (C₁.erase x) = insert y (C.erase x) := by
      ext z; simp only [C₁, Finset.mem_insert, Finset.mem_erase]
      by_cases hzu : z = u
      · subst hzu; exact ⟨fun _ ↦ Or.inr ⟨hxu.symm, hiC⟩, fun _ ↦ Or.inl rfl⟩
      · by_cases hzx : z = x
        · subst hzx; simp [hzu, hxy]
        · simp [hzu, hzx]
    rw [heq] at h₂
    exact h₁.trans h₂

/-- **Connected pebble-sliding theorem** (`Preconnected` form): in a preconnected simple graph `G`,
any two finite vertex subsets `A` and `B` of equal cardinality can be reconfigured into one another
by a finite sequence of single-edge token slides. -/
theorem Preconnected.reflTransGen_adjacentSets_of_card_eq {G : SimpleGraph V}
    (hG : G.Preconnected) {A B : Finset V} (hcard : A.card = B.card) :
    Relation.ReflTransGen (fun X Y : Finset V ↦ G.AdjacentSets (X : Set V) (Y : Set V)) A B := by
  classical
  suffices ∀ k (A : Finset V), A.card = B.card → (A \ B).card = k →
      Relation.ReflTransGen (fun X Y : Finset V ↦ G.AdjacentSets (X : Set V) (Y : Set V)) A B from
    this (A \ B).card A hcard rfl
  intro k
  induction k with
  | zero =>
    intro A hAB h0
    rw [Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)) hAB.ge]
  | succ k ih =>
    intro A hAB hk
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A \ B).card)
    obtain ⟨hxA, _⟩ := Finset.mem_sdiff.mp hx
    have hBA_pos : 0 < (B \ A).card := by
      have h1 := Finset.card_sdiff_add_card_inter A B
      have h2 := Finset.card_sdiff_add_card_inter B A
      rw [Finset.inter_comm] at h2; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hBA_pos
    obtain ⟨hyB, hyA⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨w⟩ := hG x y
    let A' : Finset V := insert y (A.erase x)
    have hstep := slide_along_path (w.toPath : G.Walk x y).length x y w.toPath.1 w.toPath.2 rfl A
      hxA hyA
    have hy_er : y ∉ A.erase x := fun hm ↦ hyA (Finset.mem_of_mem_erase hm)
    have hA'_card : A'.card = B.card := by
      rw [Finset.card_insert_of_notMem hy_er, Finset.card_erase_of_mem hxA,
        Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨x, hxA⟩), hAB]
    have hA'_sdiff : A' \ B = (A \ B).erase x := by
      ext z; simp only [A', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨h1, hzB⟩ ↦ h1.elim (fun hzy ↦ absurd (hzy ▸ hyB) hzB) fun ⟨hzx, hzA⟩ ↦
        ⟨hzx, hzA, hzB⟩, fun ⟨hzx, hzA, hzB⟩ ↦ ⟨Or.inr ⟨hzx, hzA⟩, hzB⟩⟩
    exact hstep.trans (ih A' hA'_card (by rw [hA'_sdiff, Finset.card_erase_of_mem hx, hk]; rfl))

/-- **Connected pebble-sliding theorem** (`Connected` form): in a connected simple graph `G`, any
two finite vertex subsets `A` and `B` of equal cardinality can be reconfigured into one another by
a finite sequence of single-edge token slides. -/
theorem Connected.reflTransGen_adjacentSets_of_card_eq {G : SimpleGraph V}
    (hG : G.Connected) {A B : Finset V} (hcard : A.card = B.card) :
    Relation.ReflTransGen (fun X Y : Finset V ↦ G.AdjacentSets (X : Set V) (Y : Set V)) A B :=
  hG.preconnected.reflTransGen_adjacentSets_of_card_eq hcard

end TokenMoves

/-! ### 2. Adjacent Dominating Sets -/

section AdjacentDominatingSets

variable {V W : Type*}

/-- Two vertex subsets `S` and `S'` of `G` are **adjacent dominating sets** if both dominate `G`
and `S'` is obtained from `S` by a single-edge token slide. -/
def AdjacentDominatingSets (G : SimpleGraph V) (S S' : Set V) : Prop :=
  G.IsDominatingSet S ∧ G.IsDominatingSet S' ∧ G.AdjacentSets S S'

theorem adjacentDominatingSets_def (G : SimpleGraph V) (S S' : Set V) :
    G.AdjacentDominatingSets S S' =
      (G.IsDominatingSet S ∧ G.IsDominatingSet S' ∧ G.AdjacentSets S S') := rfl

@[grind =]
theorem adjacentDominatingSets_iff (G : SimpleGraph V) (S S' : Set V) :
    G.AdjacentDominatingSets S S' ↔
      G.IsDominatingSet S ∧ G.IsDominatingSet S' ∧ G.AdjacentSets S S' := Iff.rfl

theorem AdjacentDominatingSets.isDominatingSet_left {G : SimpleGraph V} {S S' : Set V}
    (h : G.AdjacentDominatingSets S S') : G.IsDominatingSet S := h.1

theorem AdjacentDominatingSets.isDominatingSet_right {G : SimpleGraph V} {S S' : Set V}
    (h : G.AdjacentDominatingSets S S') : G.IsDominatingSet S' := h.2.1

theorem AdjacentDominatingSets.adjacentSets {G : SimpleGraph V} {S S' : Set V}
    (h : G.AdjacentDominatingSets S S') : G.AdjacentSets S S' := h.2.2

theorem AdjacentDominatingSets.ne {G : SimpleGraph V} {S S' : Set V}
    (h : G.AdjacentDominatingSets S S') : S ≠ S' := h.adjacentSets.ne

/-- Adjacency of dominating sets is symmetric. -/
@[symm]
theorem AdjacentDominatingSets.symm {G : SimpleGraph V} {S S' : Set V}
    (h : G.AdjacentDominatingSets S S') : G.AdjacentDominatingSets S' S :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem adjacentDominatingSets_comm (G : SimpleGraph V) (S S' : Set V) :
    G.AdjacentDominatingSets S S' ↔ G.AdjacentDominatingSets S' S :=
  ⟨AdjacentDominatingSets.symm, AdjacentDominatingSets.symm⟩

@[simp]
theorem AdjacentDominatingSets.irrefl {G : SimpleGraph V} {S : Set V} :
    ¬ G.AdjacentDominatingSets S S :=
  fun h ↦ h.adjacentSets.irrefl

/-- Adjacent finite dominating sets have equal cardinality. -/
theorem AdjacentDominatingSets.card_eq {G : SimpleGraph V} {S S' : Finset V}
    (h : G.AdjacentDominatingSets (S : Set V) (S' : Set V)) : S.card = S'.card :=
  h.adjacentSets.card_eq

/-- Graph isomorphisms preserve and reflect adjacency of dominating sets. -/
theorem Iso.adjacentDominatingSets_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S S' : Set V) :
    H.AdjacentDominatingSets (e '' S) (e '' S') ↔ G.AdjacentDominatingSets S S' := by
  simp only [adjacentDominatingSets_iff, e.isDominatingSet_image_iff, e.adjacentSets_image_iff]

/-- Two subsets of `G ⊕g H` are adjacent dominating sets iff either their left projections are
adjacent dominating in `G` while their right projections are equal and dominate `H`, or vice
versa. -/
theorem adjacentDominatingSets_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S S' : Set (V ⊕ W)) :
    (G ⊕g H).AdjacentDominatingSets S S' ↔
      (G.AdjacentDominatingSets (Sum.inl ⁻¹' S) (Sum.inl ⁻¹' S') ∧
          H.IsDominatingSet (Sum.inr ⁻¹' S) ∧ Sum.inr ⁻¹' S = Sum.inr ⁻¹' S') ∨
        (G.IsDominatingSet (Sum.inl ⁻¹' S) ∧ Sum.inl ⁻¹' S = Sum.inl ⁻¹' S' ∧
          H.AdjacentDominatingSets (Sum.inr ⁻¹' S) (Sum.inr ⁻¹' S')) := by
  simp only [adjacentDominatingSets_iff, isDominatingSet_sum_iff, adjacentSets_sum_iff]
  constructor
  · rintro ⟨⟨hSL, hSR⟩, ⟨hS'L, hS'R⟩, (⟨hadjL, heqR⟩ | ⟨heqL, hadjR⟩)⟩
    · exact Or.inl ⟨⟨hSL, hS'L, hadjL⟩, hSR, heqR⟩
    · exact Or.inr ⟨hSL, heqL, ⟨hSR, hS'R, hadjR⟩⟩
  · rintro (⟨⟨hSL, hS'L, hadjL⟩, hSR, heqR⟩ | ⟨hSL, heqL, ⟨hSR, hS'R, hadjR⟩⟩)
    · exact ⟨⟨hSL, hSR⟩, ⟨hS'L, heqR ▸ hSR⟩, Or.inl ⟨hadjL, heqR⟩⟩
    · exact ⟨⟨hSL, hSR⟩, ⟨heqL ▸ hSL, hS'R⟩, Or.inr ⟨heqL, hadjR⟩⟩

/-- Two subsets of `sigmaGraph G` are adjacent dominating sets iff they are adjacent dominating in
one fiber `i` and equal, dominating subsets in every other fiber `j ≠ i`. -/
theorem adjacentDominatingSets_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S S' : Set (Σ i, W i)) :
    (sigmaGraph G).AdjacentDominatingSets S S' ↔
      ∃ i, (G i).AdjacentDominatingSets (Sigma.mk i ⁻¹' S) (Sigma.mk i ⁻¹' S') ∧
        ∀ j, j ≠ i →
          (G j).IsDominatingSet (Sigma.mk j ⁻¹' S) ∧ Sigma.mk j ⁻¹' S = Sigma.mk j ⁻¹' S' := by
  simp only [adjacentDominatingSets_iff, isDominatingSet_sigmaGraph_iff,
    adjacentSets_sigmaGraph_iff]
  constructor
  · rintro ⟨hS, hS', ⟨i, hadj, hother⟩⟩
    exact ⟨i, ⟨hS i, hS' i, hadj⟩, fun j hj ↦ ⟨hS j, hother j hj⟩⟩
  · rintro ⟨i, ⟨hSi, hS'i, hadj⟩, hother⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ⟨i, hadj, fun j hj ↦ (hother j hj).2⟩⟩
    · by_cases hji : j = i
      · exact hji ▸ hSi
      · exact (hother j hji).1
    · by_cases hji : j = i
      · exact hji ▸ hS'i
      · obtain ⟨hdom, heq⟩ := hother j hji; exact heq ▸ hdom

end AdjacentDominatingSets

/-! ### 3. Secure Domination -/

section SecureDomination

variable {V W : Type*}

/-- A vertex subset `S` is a **secure dominating set** of `G` if `S` dominates `G` and every
external vertex `v ∉ S` can be defended in a single step by an adjacent dominating set containing
`v`. -/
def IsGuardSecureDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsDominatingSet S ∧ ∀ v, v ∉ S → ∃ S', G.AdjacentDominatingSets S S' ∧ v ∈ S'

theorem isGuardSecureDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsGuardSecureDominatingSet S =
      (G.IsDominatingSet S ∧ ∀ v, v ∉ S → ∃ S', G.AdjacentDominatingSets S S' ∧ v ∈ S') := rfl

@[grind =]
theorem isGuardSecureDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsGuardSecureDominatingSet S ↔
      G.IsDominatingSet S ∧ ∀ v, v ∉ S → ∃ S', G.AdjacentDominatingSets S S' ∧ v ∈ S' := Iff.rfl

/-- Every secure dominating set of `G` is a dominating set of `G`. -/
theorem IsGuardSecureDominatingSet.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsGuardSecureDominatingSet S) : G.IsDominatingSet S := hS.1

/-- Finset characterization of secure domination: every external vertex `v ∉ S` has a neighbor
`u ∈ S` whose single-edge replacement `insert v (S.erase u)` still dominates `G`. -/
theorem isGuardSecureDominatingSet_coe_iff [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    G.IsGuardSecureDominatingSet (S : Set V) ↔
      ∀ v, v ∉ S →
        ∃ u ∈ S, G.Adj u v ∧ G.IsDominatingSet ((insert v (S.erase u) : Finset V) : Set V) := by
  rw [isGuardSecureDominatingSet_iff]
  constructor
  · rintro ⟨_, hsec⟩ v hv
    obtain ⟨S', ⟨_, hdom', ⟨u, hu, v', hv', hadj, rfl⟩⟩, hvS'⟩ := hsec v hv
    have hvv' : v = v' :=
      (Set.mem_insert_iff.mp hvS').elim id fun ⟨hvS, _⟩ ↦ absurd hvS hv
    subst hvv'
    exact ⟨u, hu, hadj, by simpa [Finset.coe_insert, Finset.coe_erase] using hdom'⟩
  · intro h
    have hdom : G.IsDominatingSet (S : Set V) :=
      isDominatingSet_iff.mpr fun v ↦ or_iff_not_imp_left.mpr fun hv ↦
        let ⟨u, hu, hadj, _⟩ := h v hv; ⟨u, hu, hadj.symm⟩
    refine ⟨hdom, fun v hv ↦ ?_⟩
    obtain ⟨u, hu, hadj, hdom'⟩ := h v hv
    exact ⟨insert v ((S : Set V) \ {u}), ⟨hdom,
      by simpa [Finset.coe_insert, Finset.coe_erase] using hdom', ⟨u, hu, v, hv, hadj, rfl⟩⟩,
      Set.mem_insert v _⟩

/-- Decidability of secure domination for a finset in a finite decidable graph. -/
instance decidableIsGuardSecureDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (G.IsGuardSecureDominatingSet (S : Set V)) :=
  decidable_of_iff'
    (∀ v : V, v ∉ S →
      ∃ u ∈ S, G.Adj u v ∧ G.IsDominatingSet ((insert v (S.erase u) : Finset V) : Set V))
    (G.isGuardSecureDominatingSet_coe_iff S)

@[simp]
theorem isGuardSecureDominatingSet_univ (G : SimpleGraph V) :
    G.IsGuardSecureDominatingSet Set.univ :=
  ⟨G.isDominatingSet_univ, fun _ hv ↦ absurd (Set.mem_univ _) hv⟩

@[simp]
theorem isGuardSecureDominatingSet_empty_iff (G : SimpleGraph V) :
    G.IsGuardSecureDominatingSet ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ G.isDominatingSet_empty_iff.mp h.isDominatingSet,
    fun _ ↦ ⟨G.isDominatingSet_empty_iff.mpr ‹_›, fun v ↦ isEmptyElim v⟩⟩

/-- Graph isomorphisms preserve and reflect secure dominating sets. -/
theorem Iso.isGuardSecureDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsGuardSecureDominatingSet (e '' S) ↔ G.IsGuardSecureDominatingSet S := by
  refine ⟨fun ⟨hdom, hsec⟩ ↦ ⟨(e.isDominatingSet_image_iff S).mp hdom, fun v hv ↦ ?_⟩,
    fun ⟨hdom, hsec⟩ ↦ ⟨(e.isDominatingSet_image_iff S).mpr hdom, fun w hw ↦ ?_⟩⟩
  · have hev : e v ∉ e '' S := fun ⟨u, hu, heq⟩ ↦ hv (e.injective heq ▸ hu)
    obtain ⟨T', hadj, hvT'⟩ := hsec (e v) hev
    have heS : e.symm '' (e '' S) = S := by ext x; simp [e.symm_apply_apply]
    refine ⟨e.symm '' T', ?_, ⟨e v, hvT', e.symm_apply_apply v⟩⟩
    simpa [heS] using (e.symm.adjacentDominatingSets_image_iff (e '' S) T').mpr hadj
  · have hsymm : e.symm w ∉ S := fun hm ↦ hw ⟨e.symm w, hm, e.apply_symm_apply w⟩
    obtain ⟨S', hadj, hvS'⟩ := hsec (e.symm w) hsymm
    exact ⟨e '' S', (e.adjacentDominatingSets_image_iff S S').mpr hadj,
      ⟨e.symm w, hvS', e.apply_symm_apply w⟩⟩

private lemma sInf_card_eq_of_iso (e : V ≃ W)
    {P : Set V → Prop} {Q : Set W → Prop} (hPQ : ∀ S : Set V, Q (e '' S) ↔ P S) :
    sInf {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k} =
      sInf {k | ∃ T : Finset W, Q (T : Set W) ∧ T.card = k} := by
  congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (hPQ (S : Set V)).mpr hS
  · have hTS : e '' (e.symm '' (T : Set W)) = (T : Set W) := by ext y; simp
    exact (hPQ (T.map e.symm.toEmbedding : Set V)).mp (by simpa [Finset.coe_map, hTS] using hT)

/-- The **secure domination number** $\gamma_s(G)$ of a finite graph `G`: the minimum cardinality
of a guard-secure dominating set in `G`. -/
noncomputable def guardSecureDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, G.IsGuardSecureDominatingSet (S : Set V) ∧ S.card = k}

theorem guardSecureDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.guardSecureDominationNumber =
      sInf {k | ∃ S : Finset V, G.IsGuardSecureDominatingSet (S : Set V) ∧ S.card = k} := by
  rw [guardSecureDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a guard-secure dominating finset achieving
`G.guardSecureDominationNumber`. -/
theorem exists_isGuardSecureDominatingSet_card_eq_guardSecureDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V,
      G.IsGuardSecureDominatingSet (S : Set V) ∧ S.card = G.guardSecureDominationNumber := by
  rw [guardSecureDominationNumber_def]
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsGuardSecureDominatingSet (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

theorem guardSecureDominationNumber_le_of_isGuardSecureDominatingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsGuardSecureDominatingSet (S : Set V)) :
    G.guardSecureDominationNumber ≤ S.card := by
  rw [guardSecureDominationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- The domination number never exceeds the secure domination number: $\gamma(G) \le \gamma_s(G)$.
-/
theorem dominationNumber_le_guardSecureDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.guardSecureDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isGuardSecureDominatingSet_card_eq_guardSecureDominationNumber
  exact (G.dominationNumber_le_of_isDominatingSet hS.isDominatingSet).trans_eq hcard

theorem guardSecureDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.guardSecureDominationNumber ≤ Fintype.card V :=
  (G.guardSecureDominationNumber_le_of_isGuardSecureDominatingSet
    (S := Finset.univ) (by simp)).trans_eq Finset.card_univ

theorem one_le_guardSecureDominationNumber_of_nonempty [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    1 ≤ G.guardSecureDominationNumber :=
  G.one_le_dominationNumber_of_nonempty.trans G.dominationNumber_le_guardSecureDominationNumber

@[simp]
theorem guardSecureDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.guardSecureDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.guardSecureDominationNumber_le_card.trans_eq Fintype.card_eq_zero)

@[grind =]
theorem guardSecureDominationNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.guardSecureDominationNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := G.one_le_guardSecureDominationNumber_of_nonempty; omega,
    fun _ ↦ G.guardSecureDominationNumber_of_isEmpty⟩

/-- Graph isomorphism preserves the secure domination number. -/
theorem Iso.guardSecureDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.guardSecureDominationNumber = H.guardSecureDominationNumber := by
  rw [guardSecureDominationNumber_def, guardSecureDominationNumber_def]
  exact sInf_card_eq_of_iso e.toEquiv e.isGuardSecureDominatingSet_image_iff

end SecureDomination

/-! ### 4. Eternal Domination -/

section EternalDomination

variable {V W : Type*}

private lemma image_symm_image_family {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (ℱ : Set (Set V)) : (Set.image e.symm) '' ((Set.image e) '' ℱ) = ℱ := by
  ext S; simp only [Set.mem_image, exists_exists_and_eq_and]
  refine ⟨fun ⟨T, hT, hTS⟩ ↦ ?_, fun hS ↦ ⟨S, hS, by ext x; simp⟩⟩
  have : e.symm '' (e '' T) = T := by ext x; simp
  rwa [← hTS, this]

/-- A nonempty collection `ℱ` of vertex subsets of `G` is a **set-based eternal dominating
family** if every member dominates `G` and for every `S ∈ ℱ` and `v ∉ S` there exists `S' ∈ ℱ`
that is an adjacent dominating set to `S` with `v ∈ S'`. -/
def IsSetEternalDominatingFamily (G : SimpleGraph V) (ℱ : Set (Set V)) : Prop :=
  ℱ.Nonempty ∧ (∀ S ∈ ℱ, G.IsDominatingSet S) ∧
    ∀ S ∈ ℱ, ∀ v, v ∉ S → ∃ S' ∈ ℱ, G.AdjacentDominatingSets S S' ∧ v ∈ S'

theorem isSetEternalDominatingFamily_def (G : SimpleGraph V) (ℱ : Set (Set V)) :
    G.IsSetEternalDominatingFamily ℱ =
      (ℱ.Nonempty ∧ (∀ S ∈ ℱ, G.IsDominatingSet S) ∧
        ∀ S ∈ ℱ, ∀ v, v ∉ S → ∃ S' ∈ ℱ, G.AdjacentDominatingSets S S' ∧ v ∈ S') := rfl

@[grind =]
theorem isSetEternalDominatingFamily_iff (G : SimpleGraph V) (ℱ : Set (Set V)) :
    G.IsSetEternalDominatingFamily ℱ ↔
      ℱ.Nonempty ∧ (∀ S ∈ ℱ, G.IsDominatingSet S) ∧
        ∀ S ∈ ℱ, ∀ v, v ∉ S → ∃ S' ∈ ℱ, G.AdjacentDominatingSets S S' ∧ v ∈ S' := Iff.rfl

/-- A vertex subset `S` is a **set-based eternal dominating set** of `G` if it belongs to some
set-based eternal dominating family of `G`. -/
def IsSetEternalDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ ℱ, G.IsSetEternalDominatingFamily ℱ ∧ S ∈ ℱ

theorem isSetEternalDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsSetEternalDominatingSet S = (∃ ℱ, G.IsSetEternalDominatingFamily ℱ ∧ S ∈ ℱ) := rfl

@[grind =]
theorem isSetEternalDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsSetEternalDominatingSet S ↔ ∃ ℱ, G.IsSetEternalDominatingFamily ℱ ∧ S ∈ ℱ := Iff.rfl

/-- Every eternal dominating set of `G` is a secure dominating set of `G`. -/
theorem IsSetEternalDominatingSet.isGuardSecureDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsSetEternalDominatingSet S) : G.IsGuardSecureDominatingSet S := by
  obtain ⟨ℱ, ⟨_, hdom, hstep⟩, hmem⟩ := hS
  exact ⟨hdom S hmem, fun v hv ↦ let ⟨S', _, hadj, hv'⟩ := hstep S hmem v hv; ⟨S', hadj, hv'⟩⟩

theorem IsSetEternalDominatingSet.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsSetEternalDominatingSet S) : G.IsDominatingSet S :=
  hS.isGuardSecureDominatingSet.isDominatingSet

theorem isSetEternalDominatingFamily_singleton_univ (G : SimpleGraph V) :
    G.IsSetEternalDominatingFamily {Set.univ} :=
  ⟨Set.singleton_nonempty _, by simp, by rintro _ rfl v hv; exact absurd (Set.mem_univ v) hv⟩

@[simp]
theorem isSetEternalDominatingSet_univ (G : SimpleGraph V) : G.IsSetEternalDominatingSet Set.univ :=
  ⟨{Set.univ}, G.isSetEternalDominatingFamily_singleton_univ, rfl⟩

@[simp]
theorem isSetEternalDominatingSet_empty_iff (G : SimpleGraph V) :
    G.IsSetEternalDominatingSet ∅ ↔ IsEmpty V := by
  refine ⟨fun h ↦ G.isDominatingSet_empty_iff.mp h.isDominatingSet, fun _ ↦ ?_⟩
  have heq : (∅ : Set V) = Set.univ := Set.eq_univ_of_forall isEmptyElim
  exact heq ▸ G.isSetEternalDominatingSet_univ

private lemma isSetEternalDominatingFamily_image_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {ℱ : Set (Set V)} (hℱ : G.IsSetEternalDominatingFamily ℱ) :
    H.IsSetEternalDominatingFamily ((Set.image e) '' ℱ) := by
  obtain ⟨hne, hdom, hstep⟩ := hℱ
  refine ⟨hne.image _, ?_, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩; exact (e.isDominatingSet_image_iff S).mpr (hdom S hS)
  · rintro _ ⟨S, hS, rfl⟩ w hw
    have hv : e.symm w ∉ S := fun hm ↦ hw ⟨e.symm w, hm, e.apply_symm_apply w⟩
    obtain ⟨S', hS', hadj, hv'⟩ := hstep S hS (e.symm w) hv
    exact ⟨e '' S', ⟨S', hS', rfl⟩, (e.adjacentDominatingSets_image_iff S S').mpr hadj,
      ⟨e.symm w, hv', e.apply_symm_apply w⟩⟩

/-- Graph isomorphisms preserve and reflect eternal dominating families. -/
theorem Iso.isSetEternalDominatingFamily_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ℱ : Set (Set V)) :
    H.IsSetEternalDominatingFamily ((Set.image e) '' ℱ) ↔ G.IsSetEternalDominatingFamily ℱ :=
  ⟨fun h ↦ by simpa [image_symm_image_family e ℱ] using
    isSetEternalDominatingFamily_image_imp e.symm h, isSetEternalDominatingFamily_image_imp e⟩

/-- Graph isomorphisms preserve and reflect eternal dominating sets. -/
theorem Iso.isSetEternalDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsSetEternalDominatingSet (e '' S) ↔ G.IsSetEternalDominatingSet S := by
  refine ⟨fun ⟨𝒢, h𝒢, hmem⟩ ↦ ?_, fun ⟨ℱ, hℱ, hS⟩ ↦
    ⟨(Set.image e) '' ℱ, (e.isSetEternalDominatingFamily_image_iff ℱ).mpr hℱ, ⟨S, hS, rfl⟩⟩⟩
  have heS : e.symm '' (e '' S) = S := by ext x; simp [e.symm_apply_apply]
  exact heS ▸ ⟨(Set.image e.symm) '' 𝒢, (e.symm.isSetEternalDominatingFamily_image_iff 𝒢).mpr h𝒢,
    ⟨e '' S, hmem, rfl⟩⟩

/-- For finite vertex subsets, `IsSetEternalDominatingSet` coincides with the `Finset`-based
`IsEternalDominatingSet` invariant from `PaperLib.Combinatorics.Domination.EternalDomination`. -/
theorem isSetEternalDominatingSet_coe_iff_isEternalDominatingSet [Fintype V] (G : SimpleGraph V)
    (S : Finset V) :
    G.IsSetEternalDominatingSet (S : Set V) ↔ G.IsEternalDominatingSet S := by
  classical
  constructor
  · rintro ⟨ℱ, hℱ, hSℱ⟩
    let ℱ' : Set (Finset V) := {D : Finset V | (D : Set V) ∈ ℱ ∧ D.card = S.card}
    refine ⟨ℱ', ⟨hSℱ, rfl⟩, ⟨S, hSℱ, rfl⟩, fun D hD ↦ ?_, fun D hD r hr ↦ ?_⟩
    · exact (G.mem_dominatingSetsOfCard S.card D).mpr ⟨hℱ.2.1 (D : Set V) hD.1, hD.2⟩
    · obtain ⟨T', hT'ℱ, hadj, hrT'⟩ := hℱ.2.2 (D : Set V) hD.1 r hr
      obtain ⟨v, hv, v', hv', hadjvv', rfl⟩ :=
        (G.adjacentSets_iff (D : Set V) T').mp hadj.adjacentSets
      have hrv' : r = v' :=
        (Set.mem_insert_iff.mp hrT').elim id fun ⟨hrD, _⟩ ↦ absurd hrD hr
      subst hrv'
      let D' : Finset V := insert r (D.erase v)
      have hcoe : (D' : Set V) = insert r ((D : Set V) \ {v}) := by
        simp [D', Finset.coe_insert, Finset.coe_erase]
      have hadj_coe : G.AdjacentSets (D : Set V) (D' : Set V) := by
        rw [hcoe]
        exact ⟨v, hv, r, hr, hadjvv', rfl⟩
      refine ⟨D', ⟨hr, v, hv, hadjvv', fun x ↦ ?_⟩, hcoe ▸ hT'ℱ, hadj_coe.card_eq.symm.trans hD.2⟩
      simp only [D', Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hxv, hxD⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hxD, hxv⟩
      · rintro (rfl | ⟨hxD, hxv⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hxv, hxD⟩
  · rintro ⟨ℱ, hSℱ, hne, hdom, hstep⟩
    refine ⟨(fun D : Finset V ↦ (D : Set V)) '' ℱ, ⟨hne.image _, ?_, ?_⟩, ⟨S, hSℱ, rfl⟩⟩
    · rintro _ ⟨D, hD, rfl⟩
      exact ((G.mem_dominatingSetsOfCard S.card D).mp (hdom D hD)).1
    · rintro _ ⟨D, hD, rfl⟩ r hr
      obtain ⟨D', hmove, hD'⟩ := hstep D hD r hr
      obtain ⟨_, v, hv, hadjvr, hiff⟩ := hmove
      have hcoe : (D' : Set V) = insert r ((D : Set V) \ {v}) := by
        ext x
        simp only [Finset.mem_coe, hiff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have hdomD := ((G.mem_dominatingSetsOfCard S.card D).mp (hdom D hD)).1
      have hdomD' := ((G.mem_dominatingSetsOfCard S.card D').mp (hdom D' hD')).1
      exact ⟨(D' : Set V), ⟨D', hD', rfl⟩,
        ⟨hdomD, hdomD', hcoe ▸ ⟨v, hv, r, hr, hadjvr, rfl⟩⟩, (hiff r).mpr (Or.inl rfl)⟩

/-- Characterization of the canonical eternal domination number `G.eternalDominationNumber` as the
infimum cardinality of a set-based eternal dominating finset. -/
theorem eternalDominationNumber_eq_sInf_isSetEternalDominatingSet [Fintype V]
    (G : SimpleGraph V) :
    G.eternalDominationNumber =
      sInf {k | ∃ S : Finset V, G.IsSetEternalDominatingSet (S : Set V) ∧ S.card = k} := by
  rw [eternalDominationNumber_def]
  congr 1; ext k
  exact exists_congr fun S ↦ by
    rw [isSetEternalDominatingSet_coe_iff_isEternalDominatingSet, and_comm]

/-- Every finite graph admits a set-based eternal dominating finset achieving
`G.eternalDominationNumber`. -/
theorem exists_isSetEternalDominatingSet_card_eq_eternalDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V,
      G.IsSetEternalDominatingSet (S : Set V) ∧ S.card = G.eternalDominationNumber := by
  obtain ⟨S, hcard, hS⟩ := G.exists_isEternalDominatingSet_card_eq_eternalDominationNumber
  exact ⟨S, (G.isSetEternalDominatingSet_coe_iff_isEternalDominatingSet S).mpr hS, hcard⟩

theorem eternalDominationNumber_le_of_isSetEternalDominatingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsSetEternalDominatingSet (S : Set V)) :
    G.eternalDominationNumber ≤ S.card :=
  G.eternalDominationNumber_le_of_isEternalDominatingSet
    ((G.isSetEternalDominatingSet_coe_iff_isEternalDominatingSet S).mp hS)

/-- The secure domination number never exceeds the eternal domination number:
$\gamma_s(G) \le \gamma_\infty(G)$. -/
theorem guardSecureDominationNumber_le_eternalDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.guardSecureDominationNumber ≤ G.eternalDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isSetEternalDominatingSet_card_eq_eternalDominationNumber
  exact (G.guardSecureDominationNumber_le_of_isGuardSecureDominatingSet
    hS.isGuardSecureDominatingSet).trans_eq hcard

/-- The domination number never exceeds the eternal domination number:
$\gamma(G) \le \gamma_\infty(G)$. -/
theorem dominationNumber_le_eternalDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.eternalDominationNumber :=
  G.dominationNumber_le_guardSecureDominationNumber.trans
    G.guardSecureDominationNumber_le_eternalDominationNumber

/-- Every eternal dominating family of `G` contains a superset of any given finite independent set
`I` of `G`. -/
theorem IsSetEternalDominatingFamily.exists_superset_of_isIndepSet {G : SimpleGraph V}
    {ℱ : Set (Set V)} (hℱ : G.IsSetEternalDominatingFamily ℱ) {I : Set V}
    (hI : G.IsIndepSet I) (hIfin : I.Finite) : ∃ S ∈ ℱ, I ⊆ S := by
  refine Set.Finite.induction_on I hIfin
    (motive := fun s _ ↦ G.IsIndepSet s → ∃ S ∈ ℱ, s ⊆ S) (fun _ ↦ ?_)
    (fun {v I₀} _ _ ih hI' ↦ ?_) hI
  · obtain ⟨S, hS⟩ := hℱ.1; exact ⟨S, hS, Set.empty_subset S⟩
  · obtain ⟨S₀, hS₀, hsub⟩ := ih (hI'.mono (Set.subset_insert v I₀))
    by_cases hvS₀ : v ∈ S₀
    · exact ⟨S₀, hS₀, Set.insert_subset hvS₀ hsub⟩
    · obtain ⟨S', hS', hadj, hvS'⟩ := hℱ.2.2 S₀ hS₀ v hvS₀
      obtain ⟨u, _, v', _, hadjuv', rfl⟩ := hadj.adjacentSets
      have hvv' : v = v' :=
        (Set.mem_insert_iff.mp hvS').elim id fun ⟨hv, _⟩ ↦ absurd hv hvS₀
      subst hvv'
      refine ⟨insert v (S₀ \ {u}), hS', Set.insert_subset (Set.mem_insert v _) fun x hx ↦ ?_⟩
      refine Set.mem_insert_of_mem v ⟨hsub hx, ?_⟩
      rintro (rfl : x = u)
      exact hI' (Set.mem_insert_of_mem v hx) (Set.mem_insert v I₀) hadjuv'.ne hadjuv'

/-- Every independent finset in a finite graph `G` has cardinality at most $\gamma_\infty(G)$. -/
theorem IsIndepSet.card_le_eternalDominationNumber [Fintype V] {G : SimpleGraph V}
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) : I.card ≤ G.eternalDominationNumber := by
  classical
  obtain ⟨S₀, ⟨ℱ, hℱ, hS₀ℱ⟩, hcard⟩ :=
    G.exists_isSetEternalDominatingSet_card_eq_eternalDominationNumber
  let ℱ₀ : Set (Set V) := {T ∈ ℱ | ∃ A : Finset V, (A : Set V) = T ∧ A.card = S₀.card}
  have hℱ₀ : G.IsSetEternalDominatingFamily ℱ₀ := by
    refine ⟨⟨(S₀ : Set V), hS₀ℱ, S₀, rfl, rfl⟩, fun T hT ↦ hℱ.2.1 T hT.1, ?_⟩
    rintro T ⟨hTℱ, A, rfl, hAc⟩ v hv
    obtain ⟨T', hT'ℱ, hadj, hvT'⟩ := hℱ.2.2 (A : Set V) hTℱ v hv
    obtain ⟨u, hu, v', hv', hadjuv', rfl⟩ := hadj.adjacentSets
    let A' : Finset V := insert v' (A.erase u)
    have hcoe : (A' : Set V) = insert v' ((A : Set V) \ {u}) := by
      simp [A', Finset.coe_insert, Finset.coe_erase]
    have hadj' : G.AdjacentSets (A : Set V) (A' : Set V) := by
      rw [hcoe]; exact ⟨u, hu, v', hv', hadjuv', rfl⟩
    exact ⟨(A' : Set V), ⟨hcoe ▸ hT'ℱ, A', rfl, hadj'.card_eq.symm.trans hAc⟩,
      hcoe ▸ hadj, hcoe ▸ hvT'⟩
  obtain ⟨_, ⟨_, A, rfl, hAc⟩, hsub⟩ := hℱ₀.exists_superset_of_isIndepSet hI I.finite_toSet
  exact (Finset.card_le_card (Finset.coe_subset.mp hsub)).trans_eq (hAc.trans hcard)

/-- **Clique-cover bound**: if a finite graph `G` is covered by a family `C : ι → Set V` of cliques
indexed by a `Fintype` `ι`, then $\gamma_\infty(G) \le |\iota|$. -/
theorem eternalDominationNumber_le_of_clique_cover [Fintype V] {ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {C : ι → Set V} (hcov : (⋃ i, C i) = Set.univ)
    (hclique : ∀ i, G.IsClique (C i)) : G.eternalDominationNumber ≤ Fintype.card ι := by
  classical
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let D : Fin n → Set V := fun i ↦ C (e i) \ ⋃ j < i, C (e j)
  have hDclique : ∀ i, G.IsClique (D i) := fun i ↦ (hclique (e i)).subset Set.sdiff_subset
  have hDdisj : Pairwise fun i j ↦ Disjoint (D i) (D j) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ hxi hxj ↦
      (lt_or_gt_of_ne hij).elim (fun hlt ↦ hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩))
        fun hgt ↦ hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hDcov : ∀ v : V, ∃ i : Fin n, v ∈ D i := fun v ↦ by
    obtain ⟨idx, hvidx⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
    let Ks : Finset (Fin n) := Finset.univ.filter fun i ↦ v ∈ C (e i)
    have hKs : Ks.Nonempty :=
      ⟨e.symm idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hvidx⟩⟩
    refine ⟨Ks.min' hKs, (Finset.mem_filter.mp (Ks.min'_mem hKs)).2, ?_⟩
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    exact fun j hj hvj ↦
      not_le_of_gt hj (Ks.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩))
  let κ := {i : Fin n // (D i).Nonempty}
  have hinj : ∀ {f : κ → V}, (∀ k : κ, f k ∈ D k.1) → Function.Injective f := fun hf k₁ k₂ heq ↦ by
    apply Subtype.ext; by_contra hne
    exact Set.disjoint_left.mp (hDdisj hne) (hf k₁) (heq ▸ hf k₂)
  have hdom_range : ∀ {f : κ → V}, (∀ k : κ, f k ∈ D k.1) → G.IsDominatingSet (Set.range f) :=
    fun {f} hf ↦ isDominatingSet_iff.mpr fun v ↦ or_iff_not_imp_left.mpr fun hv ↦ by
      obtain ⟨i, hvi⟩ := hDcov v
      let k : κ := ⟨i, ⟨v, hvi⟩⟩
      exact ⟨f k, ⟨k, rfl⟩, hDclique i hvi (hf k) fun heq ↦ hv ⟨k, heq.symm⟩⟩
  let 𝒯 : Set (Set V) := {S | ∃ f : κ → V, (∀ k, f k ∈ D k.1) ∧ S = Set.range f}
  let f₀ : κ → V := fun k ↦ k.2.some
  have hf₀ : ∀ k : κ, f₀ k ∈ D k.1 := fun k ↦ k.2.some_mem
  have h𝒯 : G.IsSetEternalDominatingFamily 𝒯 := by
    refine ⟨⟨Set.range f₀, f₀, hf₀, rfl⟩, by rintro _ ⟨f, hf, rfl⟩; exact hdom_range hf, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ v hv
    obtain ⟨i, hvi⟩ := hDcov v
    let k₀ : κ := ⟨i, ⟨v, hvi⟩⟩
    let f' : κ → V := Function.update f k₀ v
    have hf' : ∀ k : κ, f' k ∈ D k.1 := fun k ↦ by
      by_cases hk : k = k₀
      · subst hk; simpa [f'] using hvi
      · simpa [f', hk] using hf k
    have hrange : Set.range f' = insert v (Set.range f \ {f k₀}) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        by_cases hk : k = k₀
        · subst hk; exact Or.inl (by simp [f'])
        · exact Or.inr ⟨⟨k, by simp [f', hk]⟩,
            fun heq ↦ hk (hinj hf (by simpa [f', hk] using heq))⟩
      · rintro (rfl | ⟨⟨k, rfl⟩, hne⟩)
        · exact ⟨k₀, by simp [f']⟩
        · have hk : k ≠ k₀ := fun h ↦ hne (congrArg f h)
          exact ⟨k, by simp [f', hk]⟩
    exact ⟨Set.range f', ⟨f', hf', rfl⟩, ⟨hdom_range hf, hdom_range hf',
      ⟨f k₀, ⟨k₀, rfl⟩, v, hv, hDclique i (hf k₀) hvi (fun heq ↦ hv ⟨k₀, heq⟩), hrange⟩⟩,
      ⟨k₀, by simp [f']⟩⟩
  let S₀ : Finset V := Finset.univ.image f₀
  have hS₀_coe : (S₀ : Set V) = Set.range f₀ := by simp [S₀]
  have hS₀_et : G.IsSetEternalDominatingSet (S₀ : Set V) := ⟨𝒯, h𝒯, hS₀_coe ▸ ⟨f₀, hf₀, rfl⟩⟩
  calc
    G.eternalDominationNumber ≤ S₀.card :=
      G.eternalDominationNumber_le_of_isSetEternalDominatingSet hS₀_et
    _ ≤ (Finset.univ : Finset κ).card := Finset.card_image_le
    _ = Fintype.card κ := Finset.card_univ
    _ ≤ Fintype.card (Fin n) := Fintype.card_subtype_le _
    _ = Fintype.card ι := Fintype.card_fin n

/-- **Complement-coloring bound**: if the complement graph `Gᶜ` is `k`-colorable, then
$\gamma_\infty(G) \le k$. -/
theorem eternalDominationNumber_le_of_colorable_compl [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hc : Gᶜ.Colorable k) : G.eternalDominationNumber ≤ k := by
  obtain ⟨col⟩ := hc
  refine (G.eternalDominationNumber_le_of_clique_cover (ι := Fin k)
    (C := fun c ↦ col ⁻¹' {c}) (by ext v; simp) fun c u hu w hw hne ↦ ?_).trans_eq
    (Fintype.card_fin k)
  by_contra hnadj
  exact col.valid ((G.compl_adj u w).mpr ⟨hne, hnadj⟩) (hu.trans hw.symm)

/-- A subset `S` is an eternal dominating set of `G ⊕g H` iff its left and right preimages are
eternal dominating sets of `G` and `H`. -/
theorem isSetEternalDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) :
    (G ⊕g H).IsSetEternalDominatingSet S ↔
      G.IsSetEternalDominatingSet (Sum.inl ⁻¹' S) ∧
        H.IsSetEternalDominatingSet (Sum.inr ⁻¹' S) := by
  constructor
  · rintro ⟨ℱ, ⟨_, hdom, hstep⟩, hSℱ⟩
    refine ⟨⟨(fun T ↦ Sum.inl ⁻¹' T) '' ℱ, ⟨⟨_, ⟨S, hSℱ, rfl⟩⟩, ?_, ?_⟩, ⟨S, hSℱ, rfl⟩⟩,
      ⟨(fun T ↦ Sum.inr ⁻¹' T) '' ℱ, ⟨⟨_, ⟨S, hSℱ, rfl⟩⟩, ?_, ?_⟩, ⟨S, hSℱ, rfl⟩⟩⟩
    · rintro _ ⟨T, hT, rfl⟩; exact ((G.isDominatingSet_sum_iff H T).mp (hdom T hT)).1
    · rintro _ ⟨T, hT, rfl⟩ u hu
      obtain ⟨T', hT', hadj, huT'⟩ := hstep T hT (.inl u) hu
      rcases (G.adjacentDominatingSets_sum_iff H T T').mp hadj with ⟨hadjL, _, _⟩ | ⟨_, heqL, _⟩
      · exact ⟨Sum.inl ⁻¹' T', ⟨T', hT', rfl⟩, hadjL, huT'⟩
      · exact (hu ((Set.ext_iff.mp heqL u).mpr huT')).elim
    · rintro _ ⟨T, hT, rfl⟩; exact ((G.isDominatingSet_sum_iff H T).mp (hdom T hT)).2
    · rintro _ ⟨T, hT, rfl⟩ w hw
      obtain ⟨T', hT', hadj, hwT'⟩ := hstep T hT (.inr w) hw
      rcases (G.adjacentDominatingSets_sum_iff H T T').mp hadj with ⟨_, _, heqR⟩ | ⟨_, _, hadjR⟩
      · exact (hw ((Set.ext_iff.mp heqR w).mpr hwT')).elim
      · exact ⟨Sum.inr ⁻¹' T', ⟨T', hT', rfl⟩, hadjR, hwT'⟩
  · rintro ⟨⟨ℱ₁, hℱ₁, hS₁⟩, ⟨ℱ₂, hℱ₂, hS₂⟩⟩
    let ℱ : Set (Set (V ⊕ W)) := {T | Sum.inl ⁻¹' T ∈ ℱ₁ ∧ Sum.inr ⁻¹' T ∈ ℱ₂}
    refine ⟨ℱ, ⟨⟨S, hS₁, hS₂⟩, fun T hT ↦
      (G.isDominatingSet_sum_iff H T).mpr ⟨hℱ₁.2.1 _ hT.1, hℱ₂.2.1 _ hT.2⟩, ?_⟩, ⟨hS₁, hS₂⟩⟩
    rintro T ⟨hT₁, hT₂⟩ (u | w) hx
    · obtain ⟨A', hA', hadjL, huA'⟩ := hℱ₁.2.2 _ hT₁ u hx
      let T' : Set (V ⊕ W) := Sum.inl '' A' ∪ Sum.inr '' (Sum.inr ⁻¹' T)
      have hT'L : Sum.inl ⁻¹' T' = A' := by ext; simp [T']
      have hT'R : Sum.inr ⁻¹' T' = Sum.inr ⁻¹' T := by ext; simp [T']
      exact ⟨T', ⟨hT'L ▸ hA', hT'R ▸ hT₂⟩, (G.adjacentDominatingSets_sum_iff H T T').mpr
        (Or.inl ⟨hT'L ▸ hadjL, hℱ₂.2.1 _ hT₂, hT'R.symm⟩), Or.inl ⟨u, huA', rfl⟩⟩
    · obtain ⟨B', hB', hadjR, hwB'⟩ := hℱ₂.2.2 _ hT₂ w hx
      let T' : Set (V ⊕ W) := Sum.inl '' (Sum.inl ⁻¹' T) ∪ Sum.inr '' B'
      have hT'L : Sum.inl ⁻¹' T' = Sum.inl ⁻¹' T := by ext; simp [T']
      have hT'R : Sum.inr ⁻¹' T' = B' := by ext; simp [T']
      exact ⟨T', ⟨hT'L ▸ hT₁, hT'R ▸ hB'⟩, (G.adjacentDominatingSets_sum_iff H T T').mpr
        (Or.inr ⟨hℱ₁.2.1 _ hT₁, hT'L.symm, hT'R ▸ hadjR⟩), Or.inr ⟨w, hwB', rfl⟩⟩

/-- The eternal domination number is additive over binary disjoint sums:
$\gamma_\infty(G \oplus H) = \gamma_\infty(G) + \gamma_\infty(H)$. -/
theorem eternalDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G ⊕g H).eternalDominationNumber =
      G.eternalDominationNumber + H.eternalDominationNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S₁, hS₁, hc₁⟩ := G.exists_isSetEternalDominatingSet_card_eq_eternalDominationNumber
    obtain ⟨S₂, hS₂, hc₂⟩ := H.exists_isSetEternalDominatingSet_card_eq_eternalDominationNumber
    have het : (G ⊕g H).IsSetEternalDominatingSet
        ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isSetEternalDominatingSet_sum_iff]
      have hL : Sum.inl ⁻¹' ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) = (S₁ : Set V) := by
        ext; simp
      have hR : Sum.inr ⁻¹' ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) = (S₂ : Set W) := by
        ext; simp
      exact ⟨hL ▸ hS₁, hR ▸ hS₂⟩
    exact ((G ⊕g H).eternalDominationNumber_le_of_isSetEternalDominatingSet het).trans_eq
      (by rw [Finset.card_disjSum, hc₁, hc₂])
  · obtain ⟨S, hS, hcard⟩ :=
      (G ⊕g H).exists_isSetEternalDominatingSet_card_eq_eternalDominationNumber
    obtain ⟨hSL, hSR⟩ := (G.isSetEternalDominatingSet_sum_iff H (S : Set (V ⊕ W))).mp hS
    have hL : Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext; simp
    have hR : Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext; simp
    rw [hL] at hSL; rw [hR] at hSR
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := S)]
    exact Nat.add_le_add (G.eternalDominationNumber_le_of_isSetEternalDominatingSet hSL)
      (H.eternalDominationNumber_le_of_isSetEternalDominatingSet hSR)

/-- A subset `S` is an eternal dominating set of `sigmaGraph G` iff every fiber `Sigma.mk i ⁻¹' S`
is an eternal dominating set of `G i`. -/
theorem isSetEternalDominatingSet_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) :
    (sigmaGraph G).IsSetEternalDominatingSet S ↔
      ∀ i, (G i).IsSetEternalDominatingSet (Sigma.mk i ⁻¹' S) := by
  classical
  constructor
  · rintro ⟨ℱ, ⟨_, hdom, hstep⟩, hSℱ⟩ i
    refine ⟨(fun T ↦ Sigma.mk i ⁻¹' T) '' ℱ, ⟨⟨_, ⟨S, hSℱ, rfl⟩⟩, ?_, ?_⟩, ⟨S, hSℱ, rfl⟩⟩
    · rintro _ ⟨T, hT, rfl⟩; exact (isDominatingSet_sigmaGraph_iff G T).mp (hdom T hT) i
    · rintro _ ⟨T, hT, rfl⟩ u hu
      obtain ⟨T', hT', hadj, huT'⟩ := hstep T hT ⟨i, u⟩ hu
      obtain ⟨i₀, hadj₀, hother⟩ := (adjacentDominatingSets_sigmaGraph_iff G T T').mp hadj
      by_cases hii₀ : i = i₀
      · subst hii₀; exact ⟨Sigma.mk i ⁻¹' T', ⟨T', hT', rfl⟩, hadj₀, huT'⟩
      · exact (hu ((Set.ext_iff.mp (hother i hii₀).2 u).mpr huT')).elim
  · intro h
    choose ℱ hℱ hmem using h
    let 𝒢 : Set (Set (Σ i, W i)) := {T | ∀ i, Sigma.mk i ⁻¹' T ∈ ℱ i}
    refine ⟨𝒢, ⟨⟨S, hmem⟩, fun T hT ↦
      (isDominatingSet_sigmaGraph_iff G T).mpr fun i ↦ (hℱ i).2.1 _ (hT i), ?_⟩, hmem⟩
    rintro T hT ⟨i, u⟩ hu
    obtain ⟨A', hA', hadj, huA'⟩ := (hℱ i).2.2 _ (hT i) u hu
    let T' : Set (Σ j, W j) := {p | if hji : p.1 = i then hji ▸ p.2 ∈ A' else p ∈ T}
    have hfib_i : Sigma.mk i ⁻¹' T' = A' := by ext v; simp [T']
    have hfib_ne : ∀ j, j ≠ i → Sigma.mk j ⁻¹' T' = Sigma.mk j ⁻¹' T := fun j hj ↦ by
      ext v; simp [T', hj]
    refine ⟨T', fun j ↦ ?_, (adjacentDominatingSets_sigmaGraph_iff G T T').mpr
      ⟨i, hfib_i ▸ hadj, fun j hj ↦ ⟨(hℱ j).2.1 _ (hT j), (hfib_ne j hj).symm⟩⟩,
      by simpa [T'] using huA'⟩
    by_cases hji : j = i
    · subst hji; exact hfib_i ▸ hA'
    · rw [hfib_ne j hji]; exact hT j

/-- The eternal domination number is additive over finite indexed disjoint unions:
$\gamma_\infty(\bigsqcup_i G_i) = \sum_i \gamma_\infty(G_i)$. -/
theorem eternalDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph G).eternalDominationNumber = ∑ i : ι, (G i).eternalDominationNumber := by
  refine le_antisymm ?_ ?_
  · classical
    choose f hf hcard using fun i ↦
      (G i).exists_isSetEternalDominatingSet_card_eq_eternalDominationNumber
    have het : (sigmaGraph G).IsSetEternalDominatingSet
        ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) :=
      (isSetEternalDominatingSet_sigmaGraph_iff G _).mpr fun i ↦ by
        have hpre : Sigma.mk i ⁻¹'
            ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) = (f i : Set (W i)) := by
          ext; simp
        exact hpre ▸ hf i
    exact ((sigmaGraph G).eternalDominationNumber_le_of_isSetEternalDominatingSet het).trans_eq
      <| by simp [Finset.card_sigma, hcard]
  · obtain ⟨S, hS, hcard⟩ :=
      (sigmaGraph G).exists_isSetEternalDominatingSet_card_eq_eternalDominationNumber
    have hfib := (isSetEternalDominatingSet_sigmaGraph_iff G (S : Set (Σ i, W i))).mp hS
    have hle : ∀ i, (G i).eternalDominationNumber ≤
        (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := fun i ↦ by
      have hi := hfib i
      have hpre : Sigma.mk i ⁻¹' (S : Set (Σ i, W i)) =
          ((S.preimage (Sigma.mk i) sigma_mk_injective.injOn : Finset (W i)) : Set (W i)) := by
        ext; simp
      rw [hpre] at hi
      exact (G i).eternalDominationNumber_le_of_isSetEternalDominatingSet hi
    have hsum : (Finset.univ.sigma fun i ↦
        S.preimage (Sigma.mk i) sigma_mk_injective.injOn) = S := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    calc
      ∑ i : ι, (G i).eternalDominationNumber
          ≤ ∑ i : ι, (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        Finset.sum_le_sum fun i _ ↦ hle i
      _ = (Finset.univ.sigma fun i ↦
            S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        (Finset.card_sigma _ _).symm
      _ = S.card := by rw [hsum]
      _ = (sigmaGraph G).eternalDominationNumber := hcard

/-- The eternal domination number of a finite graph equals the sum of the eternal domination
numbers of its connected components. -/
theorem eternalDominationNumber_eq_sum_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.eternalDominationNumber =
      ∑ c : G.ConnectedComponent, (G.induce c.supp).eternalDominationNumber := by
  rw [G.connectedComponentSigmaIso.eternalDominationNumber_eq,
    eternalDominationNumber_sigmaGraph]
  rfl

end EternalDomination

/-! ### 5. Foolproof Eternal Domination -/

section FoolproofEternalDomination

variable {V W : Type*}

/-- A nonempty collection `ℱ` of vertex subsets of `G` is a **foolproof eternal dominating family**
if every member dominates `G` and replacing any neighbor `w ∈ S` of an unguarded vertex `v ∉ S` by
`v` yields another member of `ℱ`. -/
def IsFoolproofEternalDominatingFamily (G : SimpleGraph V) (ℱ : Set (Set V)) : Prop :=
  ℱ.Nonempty ∧ (∀ S ∈ ℱ, G.IsDominatingSet S) ∧
    ∀ S ∈ ℱ, ∀ v, v ∉ S → ∀ w ∈ S, G.Adj v w → insert v (S \ {w}) ∈ ℱ

theorem isFoolproofEternalDominatingFamily_def (G : SimpleGraph V) (ℱ : Set (Set V)) :
    G.IsFoolproofEternalDominatingFamily ℱ =
      (ℱ.Nonempty ∧ (∀ S ∈ ℱ, G.IsDominatingSet S) ∧
        ∀ S ∈ ℱ, ∀ v, v ∉ S → ∀ w ∈ S, G.Adj v w → insert v (S \ {w}) ∈ ℱ) := rfl

@[grind =]
theorem isFoolproofEternalDominatingFamily_iff (G : SimpleGraph V) (ℱ : Set (Set V)) :
    G.IsFoolproofEternalDominatingFamily ℱ ↔
      ℱ.Nonempty ∧ (∀ S ∈ ℱ, G.IsDominatingSet S) ∧
        ∀ S ∈ ℱ, ∀ v, v ∉ S → ∀ w ∈ S, G.Adj v w → insert v (S \ {w}) ∈ ℱ := Iff.rfl

/-- Every foolproof eternal dominating family of `G` is an eternal dominating family of `G`. -/
theorem IsFoolproofEternalDominatingFamily.isSetEternalDominatingFamily {G : SimpleGraph V}
    {ℱ : Set (Set V)} (hℱ : G.IsFoolproofEternalDominatingFamily ℱ) :
    G.IsSetEternalDominatingFamily ℱ := by
  refine ⟨hℱ.1, hℱ.2.1, fun S hS v hv ↦ ?_⟩
  obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp (hℱ.2.1 S hS) v).resolve_left hv
  have hmem' : insert v (S \ {w}) ∈ ℱ := hℱ.2.2 S hS v hv w hw hadj
  exact ⟨insert v (S \ {w}), hmem',
    ⟨hℱ.2.1 S hS, hℱ.2.1 _ hmem', ⟨w, hw, v, hv, hadj.symm, rfl⟩⟩, Set.mem_insert v _⟩

/-- A vertex subset `S` is a **foolproof eternal dominating set** of `G` if it belongs to some
foolproof eternal dominating family of `G`. -/
def IsFoolproofEternalDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ ℱ, G.IsFoolproofEternalDominatingFamily ℱ ∧ S ∈ ℱ

theorem isFoolproofEternalDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsFoolproofEternalDominatingSet S =
      (∃ ℱ, G.IsFoolproofEternalDominatingFamily ℱ ∧ S ∈ ℱ) := rfl

@[grind =]
theorem isFoolproofEternalDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsFoolproofEternalDominatingSet S ↔
      ∃ ℱ, G.IsFoolproofEternalDominatingFamily ℱ ∧ S ∈ ℱ := Iff.rfl

/-- Every foolproof eternal dominating set of `G` is an eternal dominating set of `G`. -/
theorem IsFoolproofEternalDominatingSet.isSetEternalDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFoolproofEternalDominatingSet S) : G.IsSetEternalDominatingSet S :=
  let ⟨ℱ, hℱ, hmem⟩ := hS; ⟨ℱ, hℱ.isSetEternalDominatingFamily, hmem⟩

@[simp]
theorem isFoolproofEternalDominatingSet_univ (G : SimpleGraph V) :
    G.IsFoolproofEternalDominatingSet Set.univ :=
  ⟨{Set.univ}, ⟨Set.singleton_nonempty _, by simp,
    by rintro _ rfl v hv; exact absurd (Set.mem_univ v) hv⟩, rfl⟩

@[simp]
theorem isFoolproofEternalDominatingSet_empty_iff (G : SimpleGraph V) :
    G.IsFoolproofEternalDominatingSet ∅ ↔ IsEmpty V := by
  refine ⟨fun h ↦ G.isSetEternalDominatingSet_empty_iff.mp h.isSetEternalDominatingSet, fun _ ↦ ?_⟩
  have heq : (∅ : Set V) = Set.univ := Set.eq_univ_of_forall isEmptyElim
  exact heq ▸ G.isFoolproofEternalDominatingSet_univ

private lemma isFoolproofEternalDominatingFamily_image_imp {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {ℱ : Set (Set V)}
    (hℱ : G.IsFoolproofEternalDominatingFamily ℱ) :
    H.IsFoolproofEternalDominatingFamily ((Set.image e) '' ℱ) := by
  obtain ⟨hne, hdom, hstep⟩ := hℱ
  refine ⟨hne.image _, ?_, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩; exact (e.isDominatingSet_image_iff S).mpr (hdom S hS)
  · rintro _ ⟨S, hS, rfl⟩ v hv _ ⟨w, hw, rfl⟩ hadj
    have hsymm_v : e.symm v ∉ S := fun hm ↦ hv ⟨e.symm v, hm, e.apply_symm_apply v⟩
    have hadj' : G.Adj (e.symm v) w := e.map_adj_iff.mp (by rwa [e.apply_symm_apply])
    refine ⟨insert (e.symm v) (S \ {w}), hstep S hS (e.symm v) hsymm_v w hw hadj', ?_⟩
    rw [Set.image_insert_eq, e.apply_symm_apply, Set.image_sdiff e.injective, Set.image_singleton]

/-- Graph isomorphisms preserve and reflect foolproof eternal dominating families. -/
theorem Iso.isFoolproofEternalDominatingFamily_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ℱ : Set (Set V)) :
    H.IsFoolproofEternalDominatingFamily ((Set.image e) '' ℱ) ↔
      G.IsFoolproofEternalDominatingFamily ℱ :=
  ⟨fun h ↦ by simpa [image_symm_image_family e ℱ] using
    isFoolproofEternalDominatingFamily_image_imp e.symm h,
    isFoolproofEternalDominatingFamily_image_imp e⟩

/-- Graph isomorphisms preserve and reflect foolproof eternal dominating sets. -/
theorem Iso.isFoolproofEternalDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsFoolproofEternalDominatingSet (e '' S) ↔ G.IsFoolproofEternalDominatingSet S := by
  refine ⟨fun ⟨𝒢, h𝒢, hmem⟩ ↦ ?_, fun ⟨ℱ, hℱ, hS⟩ ↦
    ⟨(Set.image e) '' ℱ, (e.isFoolproofEternalDominatingFamily_image_iff ℱ).mpr hℱ, ⟨S, hS, rfl⟩⟩⟩
  have heS : e.symm '' (e '' S) = S := by ext x; simp [e.symm_apply_apply]
  exact heS ▸ ⟨(Set.image e.symm) '' 𝒢,
    (e.symm.isFoolproofEternalDominatingFamily_image_iff 𝒢).mpr h𝒢, ⟨e '' S, hmem, rfl⟩⟩

/-- The **foolproof eternal domination number** $\gamma_{\mathrm{fp}}(G)$ of a finite graph `G`:
the minimum cardinality of a foolproof eternal dominating set in `G`. -/
noncomputable def foolproofEternalDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, G.IsFoolproofEternalDominatingSet (S : Set V) ∧ S.card = k}

theorem foolproofEternalDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.foolproofEternalDominationNumber =
      sInf {k | ∃ S : Finset V, G.IsFoolproofEternalDominatingSet (S : Set V) ∧ S.card = k} := by
  rw [foolproofEternalDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a foolproof eternal dominating finset achieving
`G.foolproofEternalDominationNumber`. -/
theorem exists_isFoolproofEternalDominatingSet_card_eq_foolproofEternalDominationNumber
    [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsFoolproofEternalDominatingSet (S : Set V) ∧
      S.card = G.foolproofEternalDominationNumber := by
  rw [foolproofEternalDominationNumber_def]
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsFoolproofEternalDominatingSet (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

theorem foolproofEternalDominationNumber_le_of_isFoolproofEternalDominatingSet [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsFoolproofEternalDominatingSet (S : Set V)) :
    G.foolproofEternalDominationNumber ≤ S.card := by
  rw [foolproofEternalDominationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- The eternal domination number never exceeds the foolproof eternal domination number:
$\gamma_\infty(G) \le \gamma_{\mathrm{fp}}(G)$. -/
theorem eternalDominationNumber_le_foolproofEternalDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    G.eternalDominationNumber ≤ G.foolproofEternalDominationNumber := by
  obtain ⟨S, hS, hcard⟩ :=
    G.exists_isFoolproofEternalDominatingSet_card_eq_foolproofEternalDominationNumber
  exact (G.eternalDominationNumber_le_of_isSetEternalDominatingSet
    hS.isSetEternalDominatingSet).trans_eq hcard

theorem foolproofEternalDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.foolproofEternalDominationNumber ≤ Fintype.card V :=
  (G.foolproofEternalDominationNumber_le_of_isFoolproofEternalDominatingSet
    (S := Finset.univ) (by simp)).trans_eq Finset.card_univ

theorem one_le_foolproofEternalDominationNumber_of_nonempty [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.foolproofEternalDominationNumber :=
  G.one_le_eternalDominationNumber_of_nonempty.trans
    G.eternalDominationNumber_le_foolproofEternalDominationNumber

@[simp]
theorem foolproofEternalDominationNumber_of_isEmpty [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : G.foolproofEternalDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.foolproofEternalDominationNumber_le_card.trans_eq Fintype.card_eq_zero)

@[grind =]
theorem foolproofEternalDominationNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.foolproofEternalDominationNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := G.one_le_foolproofEternalDominationNumber_of_nonempty; omega,
    fun _ ↦ G.foolproofEternalDominationNumber_of_isEmpty⟩

/-- Graph isomorphism preserves the foolproof eternal domination number. -/
theorem Iso.foolproofEternalDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.foolproofEternalDominationNumber = H.foolproofEternalDominationNumber := by
  rw [foolproofEternalDominationNumber_def, foolproofEternalDominationNumber_def]
  exact sInf_card_eq_of_iso e.toEquiv e.isFoolproofEternalDominatingSet_image_iff

/-- Every vertex subset `S` of a finite graph `G` of cardinality at least `|V| - δ(G)` dominates
`G`. -/
theorem isDominatingSet_of_card_sub_minDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hcard : Fintype.card V - G.minDegree ≤ S.card) :
    G.IsDominatingSet (S : Set V) := by
  classical
  rw [isDominatingSet_iff]
  intro u
  refine or_iff_not_imp_left.mpr fun hu ↦ ?_
  by_contra hno
  push Not at hno
  have hsub : insert u (G.neighborFinset u) ⊆ Finset.univ \ S := fun w hw ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, (Finset.mem_insert.mp hw).elim
      (fun hwu ↦ hwu ▸ hu) fun hwu hwS ↦ hno w hwS ((G.mem_neighborFinset u w).mp hwu)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
    G.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ] at hle
  have hmin : G.minDegree ≤ G.degree u := G.minDegree_le_degree u
  omega

/-- **Minimum-degree bound**: for every finite graph `G`,
$\gamma_{\mathrm{fp}}(G) \le |V| - \delta(G)$. -/
theorem foolproofEternalDominationNumber_le_card_sub_minDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.foolproofEternalDominationNumber ≤ Fintype.card V - G.minDegree := by
  classical
  set k := Fintype.card V - G.minDegree
  obtain ⟨S₀, -, hS₀_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simp [k] : k ≤ (Finset.univ : Finset V).card)
  let ℱ : Set (Set V) := {T | ∃ S : Finset V, (S : Set V) = T ∧ S.card = k}
  have hℱ : G.IsFoolproofEternalDominatingFamily ℱ := by
    refine ⟨⟨(S₀ : Set V), S₀, rfl, hS₀_card⟩,
      by rintro _ ⟨S, rfl, hSc⟩; exact G.isDominatingSet_of_card_sub_minDegree_le hSc.ge, ?_⟩
    rintro _ ⟨S, rfl, hSc⟩ v hv w hw _
    let S' : Finset V := insert v (S.erase w)
    have hv_er : v ∉ S.erase w := fun hm ↦ hv (Finset.mem_of_mem_erase hm)
    refine ⟨S', by simp [S', Finset.coe_insert, Finset.coe_erase], ?_⟩
    rw [Finset.card_insert_of_notMem hv_er, Finset.card_erase_of_mem hw,
      Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨w, hw⟩), hSc]
  exact (G.foolproofEternalDominationNumber_le_of_isFoolproofEternalDominatingSet
    ⟨ℱ, hℱ, S₀, rfl, hS₀_card⟩).trans_eq hS₀_card

end FoolproofEternalDomination

/-! ### 6. Nontrivial Benchmark Witnesses -/

section Witnesses

variable {V : Type*}

/-- Every nonempty complete graph $K_V$ has foolproof eternal domination number `1`. -/
theorem foolproofEternalDominationNumber_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).foolproofEternalDominationNumber = 1 := by
  classical
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_foolproofEternalDominationNumber_of_nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let ℱ : Set (Set V) := {T | ∃ u : V, T = {u}}
  have hℱ : (⊤ : SimpleGraph V).IsFoolproofEternalDominatingFamily ℱ := by
    refine ⟨⟨{v₀}, v₀, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩
      exact isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ ⟨u, rfl, hx⟩
    · rintro _ ⟨u, rfl⟩ v _ w hw _
      obtain rfl : w = u := by simpa using hw
      exact ⟨v, by ext x; simp⟩
  exact ((⊤ : SimpleGraph V).foolproofEternalDominationNumber_le_of_isFoolproofEternalDominatingSet
    (S := {v₀}) ⟨ℱ, hℱ, v₀, by simp⟩).trans_eq (Finset.card_singleton v₀)

/-- Every nonempty complete graph $K_V$ has secure domination number `1`. -/
theorem guardSecureDominationNumber_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).guardSecureDominationNumber = 1 :=
  le_antisymm
    ((⊤ : SimpleGraph V).guardSecureDominationNumber_le_eternalDominationNumber.trans_eq
      eternalDominationNumber_top)
    (⊤ : SimpleGraph V).one_le_guardSecureDominationNumber_of_nonempty

/-- The edgeless graph $\overline{K_V}$ on a finite vertex type `V` has secure domination number
`|V|`. -/
theorem guardSecureDominationNumber_bot [Fintype V] :
    (⊥ : SimpleGraph V).guardSecureDominationNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).guardSecureDominationNumber_le_card ?_
  obtain ⟨S, hS, hcard⟩ :=
    (⊥ : SimpleGraph V).exists_isGuardSecureDominatingSet_card_eq_guardSecureDominationNumber
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
    by_contra hu
    obtain ⟨v, _, hadj⟩ := (isDominatingSet_iff.mp hS.isDominatingSet u).resolve_left hu
    exact (bot_adj u v).mp hadj
  rw [← hcard, huniv, Finset.card_univ]

/-- The edgeless graph $\overline{K_V}$ on a finite vertex type `V` has foolproof eternal
domination number `|V|`. -/
theorem foolproofEternalDominationNumber_bot [Fintype V] :
    (⊥ : SimpleGraph V).foolproofEternalDominationNumber = Fintype.card V :=
  le_antisymm (⊥ : SimpleGraph V).foolproofEternalDominationNumber_le_card
    (eternalDominationNumber_bot.symm.trans_le
      (⊥ : SimpleGraph V).eternalDominationNumber_le_foolproofEternalDominationNumber)

/-- The $4$-vertex path graph $P_4$ has eternal domination number `2`. -/
theorem eternalDominationNumber_pathGraph_four :
    (pathGraph 4).eternalDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · let C : Fin 2 → Set (Fin 4) := ![{0, 1}, {2, 3}]
    have hcov : (⋃ i, C i) = Set.univ := by ext x; fin_cases x <;> simp [C]
    have hclique : ∀ i, (pathGraph 4).IsClique (C i) := by
      intro i u hu v hv hne
      fin_cases i <;> fin_cases u <;> fin_cases v <;> simp [C, pathGraph_adj] at hu hv hne ⊢
    exact ((pathGraph 4).eternalDominationNumber_le_of_clique_cover hcov hclique).trans_eq
      (Fintype.card_fin 2)
  · let I : Finset (Fin 4) := {0, 3}
    have hI : (pathGraph 4).IsIndepSet (I : Set (Fin 4)) := by
      intro u hu v hv hne
      simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [pathGraph_adj] at hne ⊢
    simpa [I] using hI.card_le_eternalDominationNumber

/-- The $4$-vertex path graph $P_4$ has foolproof eternal domination number `3`. -/
theorem foolproofEternalDominationNumber_pathGraph_four :
    (pathGraph 4).foolproofEternalDominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · have hmin : 1 ≤ (pathGraph 4).minDegree :=
      (pathGraph 4).le_minDegree_of_forall_le_degree 1 fun v ↦ by fin_cases v <;> decide
    have hle := (pathGraph 4).foolproofEternalDominationNumber_le_card_sub_minDegree
    rw [Fintype.card_fin] at hle; omega
  · obtain ⟨S, ⟨ℱ, hℱ, hSℱ⟩, hcard⟩ :=
      (pathGraph 4).exists_isFoolproofEternalDominatingSet_card_eq_foolproofEternalDominationNumber
    have h2 : 2 ≤ S.card := by
      have := (pathGraph 4).eternalDominationNumber_le_foolproofEternalDominationNumber
      rwa [eternalDominationNumber_pathGraph_four, ← hcard] at this
    by_contra hlt
    have hcard2 : S.card = 2 := by omega
    have hslide : ∀ {a b c : Fin 4}, ({a, b} : Set (Fin 4)) ∈ ℱ →
        c ∉ ({a, b} : Set (Fin 4)) → a ≠ b → (pathGraph 4).Adj c b →
        ({a, c} : Set (Fin 4)) ∈ ℱ := fun {a b c} hm hc hab hadj ↦ by
      have h' := hℱ.2.2 _ hm c hc b (by simp) hadj
      have heq : insert c (({a, b} : Set (Fin 4)) \ {b}) = {a, c} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        by_cases hxc : x = c
        · subst hxc; simp
        · by_cases hxa : x = a
          · subst hxa; simp [hxc, hab]
          · simp [hxc, hxa]
      rwa [heq] at h'
    have h01 : ({0, 1} : Set (Fin 4)) ∉ ℱ := fun hm ↦ by
      obtain ⟨v, hv, hadj⟩ := (isDominatingSet_iff.mp (hℱ.2.1 _ hm) 3).resolve_left (by decide)
      rcases hv with rfl | rfl <;> revert hadj <;> decide
    have h23 : ({2, 3} : Set (Fin 4)) ∉ ℱ := fun hm ↦ by
      obtain ⟨v, hv, hadj⟩ := (isDominatingSet_iff.mp (hℱ.2.1 _ hm) 0).resolve_left (by decide)
      rcases hv with rfl | rfl <;> revert hadj <;> decide
    have h02 : ({0, 2} : Set (Fin 4)) ∉ ℱ := fun hm ↦
      h01 (hslide hm (by decide) (by decide) (by decide))
    have h13 : ({1, 3} : Set (Fin 4)) ∉ ℱ := fun hm ↦
      h23 (Set.pair_comm (3 : Fin 4) 2 ▸
        hslide (Set.pair_comm (1 : Fin 4) 3 ▸ hm) (by decide) (by decide) (by decide))
    have h03 : ({0, 3} : Set (Fin 4)) ∉ ℱ := fun hm ↦
      h13 (Set.pair_comm (3 : Fin 4) 1 ▸
        hslide (Set.pair_comm (0 : Fin 4) 3 ▸ hm) (by decide) (by decide) (by decide))
    have h12 : ({1, 2} : Set (Fin 4)) ∉ ℱ := fun hm ↦
      h02 (Set.pair_comm (2 : Fin 4) 0 ▸
        hslide (Set.pair_comm (1 : Fin 4) 2 ▸ hm) (by decide) (by decide) (by decide))
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard2
    rw [Finset.coe_insert, Finset.coe_singleton] at hSℱ
    fin_cases a <;> fin_cases b <;>
      first
      | exact hab rfl
      | exact h01 hSℱ | exact h01 (Set.pair_comm _ _ ▸ hSℱ)
      | exact h02 hSℱ | exact h02 (Set.pair_comm _ _ ▸ hSℱ)
      | exact h03 hSℱ | exact h03 (Set.pair_comm _ _ ▸ hSℱ)
      | exact h12 hSℱ | exact h12 (Set.pair_comm _ _ ▸ hSℱ)
      | exact h13 hSℱ | exact h13 (Set.pair_comm _ _ ▸ hSℱ)
      | exact h23 hSℱ | exact h23 (Set.pair_comm _ _ ▸ hSℱ)

/-- $P_4$ strictly separates the eternal and foolproof eternal domination numbers:
$\gamma_\infty(P_4) = 2 < 3 = \gamma_{\mathrm{fp}}(P_4)$. -/
theorem eternalDominationNumber_lt_foolproofEternalDominationNumber_pathGraph_four :
    (pathGraph 4).eternalDominationNumber < (pathGraph 4).foolproofEternalDominationNumber := by
  rw [eternalDominationNumber_pathGraph_four, foolproofEternalDominationNumber_pathGraph_four]
  omega

end Witnesses

end SimpleGraph
