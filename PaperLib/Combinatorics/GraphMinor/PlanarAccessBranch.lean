/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessSubdiv

/-!
# Branch-Path Operations Preserving 3-Connected Subdivisions

This module defines the `SameBranchPath` relation on subdivisions of 3-connected graphs and proves
that the three core augmentation operations preserve `IsSubdivThreeConn`:

1. `IsSubdivThreeConn.addEdge_of_not_sameBranchPath`: adding an edge between vertices not on a
   common closed branch path.
2. `subdivEdgeOneGraph`, `IsSubdivThreeConn.subdivEdgeOne`: subdividing an existing edge by a new
   vertex.
3. `addVertexThreeGraph`, `IsSubdivThreeConn.addVertexThree`: attaching a new degree-3 vertex to
   three distinct branch vertices.
-/

@[expose] public section

namespace SimpleGraph

open TauCeti

universe u

section SubdivOperations

variable {V W : Type u}

/-- Two vertices `u, v` lie on a common closed branch path of `G` if there is a simple path
between them whose strictly internal vertices all have degree 2. -/
def SameBranchPath (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ ∀ z ∈ p.support, z ≠ u → z ≠ v → G.HasDegTwo z

lemma sameBranchPath_refl (G : SimpleGraph V) (u : V) : G.SameBranchPath u u :=
  ⟨Walk.nil, Walk.IsPath.nil, fun z hz hzu _ ↦ (hzu (by simpa using hz)).elim⟩

lemma SameBranchPath.symm {G : SimpleGraph V} {u v : V} (h : G.SameBranchPath u v) :
    G.SameBranchPath v u := by
  obtain ⟨p, hp, hint⟩ := h
  exact ⟨p.reverse, hp.reverse, fun z hz hzv hzu ↦
    hint z (List.mem_reverse.mp (Walk.support_reverse p ▸ hz)) hzu hzv⟩

lemma sameBranchPath_of_adj {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    G.SameBranchPath u v :=
  ⟨Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]),
    fun z hz hzu hzv ↦ by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> contradiction⟩

lemma not_adj_of_not_sameBranchPath {G : SimpleGraph V} {u v : V} (h : ¬ G.SameBranchPath u v) :
    ¬ G.Adj u v := fun hadj ↦ h (sameBranchPath_of_adj hadj)

/-- Lifting `SameBranchPath` back from `contractEdgeSubtype G v w` (for a degree-2 vertex `w` with
non-adjacent neighbors `u, v`) to `G`. -/
lemma sameBranchPath_of_contractVertex {G : SimpleGraph V} [Finite V]
    {w u v : V} (hu : G.Adj w u) (hv : G.Adj w v) (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hdeg : ∀ x, G.Adj w x → x = u ∨ x = v)
    {a b : {t : V // t ≠ w}} (h : (contractEdgeSubtype G v w).SameBranchPath a b) :
    G.SameBranchPath a.1 b.1 := by
  classical
  obtain ⟨p, hp, hint⟩ := h
  have hlift : ∀ {x y : {t : V // t ≠ w}} (q : (contractEdgeSubtype G v w).Walk x y),
      ∃ r : G.Walk x.1 y.1, ∀ z ∈ r.support, z = w ∨ ∃ t ∈ q.support, t.1 = z := by
    intro x y q
    induction q with
    | nil =>
      exact ⟨Walk.nil, fun z hz ↦
        Or.inr ⟨_, List.mem_cons_self, Eq.symm (by simpa using hz)⟩⟩
    | @cons p₁ p₂ p₃ hadj q' ih =>
      obtain ⟨r', hr'⟩ := ih
      rw [contractVertex_adj_iff] at hadj
      rcases hadj.2 with hG | ⟨hp1v, hwp2⟩ | ⟨hp2v, hp1w⟩
      · refine ⟨Walk.cons hG r', fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inr ⟨p₁, List.mem_cons_self, rfl⟩
        · rcases hr' z hz' with rfl | ⟨t, ht, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, rfl⟩
      · refine ⟨Walk.cons (hp1v.symm ▸ hv.symm) (Walk.cons hwp2 r'), fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact Or.inr ⟨p₁, List.mem_cons_self, rfl⟩
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · exact Or.inl rfl
          · rcases hr' z hz2 with rfl | ⟨t, ht, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, rfl⟩
      · refine ⟨Walk.cons hp1w (Walk.cons (hp2v.symm ▸ hv) r'), fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact Or.inr ⟨p₁, List.mem_cons_self, rfl⟩
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · exact Or.inl rfl
          · rcases hr' z hz2 with rfl | ⟨t, ht, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, rfl⟩
  obtain ⟨r, hr⟩ := hlift p
  refine ⟨r.toPath.1, r.toPath.2, fun z hz hza hzb ↦ ?_⟩
  have hzr : z ∈ r.support := Walk.support_toPath_subset_support r hz
  rcases hr z hzr with rfl | ⟨t, ht, rfl⟩
  · exact ⟨u, v, hu, hv, huv_ne, hdeg⟩
  · have hta : t ≠ a := fun h' ↦ hza (congrArg Subtype.val h')
    have htb : t ≠ b := fun h' ↦ hzb (congrArg Subtype.val h')
    exact (hasDegTwo_contractVertex_iff hu hv huv_ne huv_nadj hdeg t).mp (hint t ht hta htb)

/-- Lifting reachability along any map whose adjacency steps lift to reachability. -/
lemma reachable_map_of_step {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : α → β) (hf : ∀ {x y : α}, G.Adj x y → H.Reachable (f x) (f y))
    {a b : α} (h : G.Reachable a b) : H.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (hf hadj).trans ih

/-- Deleting at most one vertex from a finite 3-vertex-connected graph leaves a 2-vertex-connected
graph. -/
lemma isVertexConnected_two_induce_compl_of_encard_le_one {G : SimpleGraph V} [Finite V]
    (h3 : G.IsVertexConnected 3) {S : Set V} (hS : S.encard ≤ 1) :
    (G.induce Sᶜ).IsVertexConnected 2 := by
  classical
  cases nonempty_fintype V
  rw [isVertexConnected_iff]
  refine ⟨?_, fun T hT ↦ ?_⟩
  · have h4 : 4 ≤ Nat.card V := h3.add_one_le_natCard (n := 3)
    rw [Nat.card_eq_fintype_card] at h4
    have hSf : S.toFinset.card ≤ 1 := by
      have h1 : (S.toFinset.card : ℕ∞) ≤ 1 := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
        exact hS
      exact_mod_cast h1
    have hcard_c : Fintype.card (Sᶜ : Set V) = Fintype.card V - S.toFinset.card := by
      have h1 := Fintype.card_compl_set S
      have h2 : Fintype.card S = S.toFinset.card := (Set.toFinset_card S).symm
      omega
    rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, hcard_c]
    exact_mod_cast (show 2 + 1 ≤ Fintype.card V - S.toFinset.card by omega)
  · intro x y
    let U : Set V := S ∪ Subtype.val '' T
    have hU_lt : U.encard < (3 : ℕ∞) := by
      have h1 : (Subtype.val '' T).encard = T.encard :=
        Subtype.val_injective.injOn.encard_image
      have h2 : U.encard ≤ T.encard + S.encard := by
        rw [← h1, add_comm]; exact Set.encard_union_le _ _
      have hTcoe : T.encard = (T.toFinset.card : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
      have hScoe : S.encard = (S.toFinset.card : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
      have hTfin : T.toFinset.card < 2 := by rw [hTcoe] at hT; exact_mod_cast hT
      have hSfin : S.toFinset.card ≤ 1 := by rw [hScoe] at hS; exact_mod_cast hS
      calc U.encard ≤ T.encard + S.encard := h2
        _ = ((T.toFinset.card + S.toFinset.card : ℕ) : ℕ∞) := by
          rw [hTcoe, hScoe, Nat.cast_add]
        _ < (3 : ℕ∞) := by
          exact_mod_cast (show T.toFinset.card + S.toFinset.card < 3 by omega)
    have hxU : x.1.1 ∉ U := by
      rintro (hxS | ⟨t, ht, htx⟩)
      · exact x.1.2 hxS
      · exact x.2 (Subtype.ext htx ▸ ht)
    have hyU : y.1.1 ∉ U := by
      rintro (hyS | ⟨t, ht, hty⟩)
      · exact y.1.2 hyS
      · exact y.2 (Subtype.ext hty ▸ ht)
    have hpre := ((isVertexConnected_iff (G := G) (k := 3)).mp h3).2 hU_lt
    let f : (Uᶜ : Set V) → (Tᶜ : Set (Sᶜ : Set V)) := fun w ↦
      ⟨⟨w.1, fun h ↦ w.2 (Or.inl h)⟩, fun h ↦ w.2 (Or.inr ⟨_, h, rfl⟩)⟩
    exact reachable_map_of_step f (fun hadj ↦ Adj.reachable hadj)
      (hpre ⟨x.1.1, hxU⟩ ⟨y.1.1, hyU⟩)

/-- Deleting any two edges from a finite 3-vertex-connected graph leaves it connected. -/
lemma connected_deleteTwoEdges_of_isVertexConnected_three {G : SimpleGraph V} [Finite V]
    (h3 : G.IsVertexConnected 3) (u₁ v₁ u₂ v₂ : V) :
    (G.deleteEdges {s(u₁, v₁), s(u₂, v₂)}).Connected := by
  classical
  have hconn : G.Connected := h3.connected (by decide)
  have hreach_edge : ∀ (a b c d : V),
      (G.deleteEdges {s(a, b), s(c, d)}).Reachable a b := by
    intro a b c d
    by_cases hab : a = b
    · subst hab; exact Reachable.refl _
    · by_cases hex : ∃ p : V, (p = c ∨ p = d) ∧ p ≠ a ∧ p ≠ b
      · obtain ⟨p, hpcd, hpa, hpb⟩ := hex
        have h2p : (G.induce ({p}ᶜ : Set V)).IsVertexConnected 2 :=
          isVertexConnected_two_induce_compl_of_encard_le_one h3
            (by rw [Set.encard_singleton])
        have hdel := connected_deleteEdge_of_isVertexConnected_two h2p
          ⟨a, Ne.symm hpa⟩ ⟨b, Ne.symm hpb⟩
        exact reachable_map_of_step (fun r : ({p}ᶜ : Set V) ↦ r.1) (fun {r₁ r₂} hadj ↦ by
          rw [deleteEdges_adj] at hadj
          refine Adj.reachable (deleteEdges_adj.mpr ⟨hadj.1, fun hmem ↦ ?_⟩)
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h1 | h2
          · apply hadj.2
            rw [Set.mem_singleton_iff, Sym2.eq_iff]
            rcases Sym2.eq_iff.mp h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
            · exact Or.inl ⟨Subtype.ext h1a, Subtype.ext h1b⟩
            · exact Or.inr ⟨Subtype.ext h1a, Subtype.ext h1b⟩
          · rcases Sym2.eq_iff.mp h2 with ⟨hc, hd⟩ | ⟨hd, hc⟩
            · rcases hpcd with rfl | rfl
              · exact r₁.2 hc
              · exact r₂.2 hd
            · rcases hpcd with rfl | rfl
              · exact r₂.2 hc
              · exact r₁.2 hd)
          (hdel ⟨a, Ne.symm hpa⟩ ⟨b, Ne.symm hpb⟩)
      · have h2 := isVertexConnected_two_of_three h3
        have hdel := connected_deleteEdge_of_isVertexConnected_two h2 a b
        exact reachable_map_of_step id (fun {r₁ r₂} hadj ↦ by
          rw [deleteEdges_adj] at hadj
          refine Adj.reachable (deleteEdges_adj.mpr ⟨hadj.1, fun hmem ↦ ?_⟩)
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h1 | h2
          · exact hadj.2 h1
          · have hc : c = a ∨ c = b := by
              by_contra h; push Not at h; exact hex ⟨c, Or.inl rfl, h.1, h.2⟩
            have hd : d = a ∨ d = b := by
              by_contra h; push Not at h; exact hex ⟨d, Or.inr rfl, h.1, h.2⟩
            rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
            · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hadj.1.ne rfl
            · exact hadj.2 h2
            · exact hadj.2 (by simpa [Sym2.eq_swap] using h2)
            · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                exact hadj.1.ne rfl)
          (hdel a b)
  refine { preconnected := fun x y ↦ ?_, nonempty := hconn.nonempty }
  obtain ⟨p⟩ := hconn x y
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj _ ih =>
    by_cases h1 : s(a, b) = s(u₁, v₁)
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hreach_edge _ _ _ _).trans ih
      · exact (hreach_edge _ _ _ _).symm.trans ih
    · by_cases h2 : s(a, b) = s(u₂, v₂)
      · have hswap : G.deleteEdges {s(u₁, v₁), s(u₂, v₂)} =
            G.deleteEdges {s(u₂, v₂), s(u₁, v₁)} := by
          rw [Set.pair_comm]
        rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hswap.symm ▸ hreach_edge _ _ u₁ v₁).trans ih
        · exact (hswap.symm ▸ (hreach_edge _ _ u₁ v₁).symm).trans ih
      · exact (Adj.reachable (deleteEdges_adj.mpr ⟨hadj, fun hm ↦ by
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          exact hm.elim h1 h2⟩)).trans ih

/-- Subcase 2b: subdividing one edge of a 3-connected graph at `a` and adding an edge `a ~ b`
to a vertex `b ∉ {u, v}` produces a 3-vertex-connected graph. -/
lemma isVertexConnected_three_of_subdiv_one_addEdge {H : SimpleGraph W} [Finite W]
    {a u v b : W} (hu : H.Adj a u) (hv : H.Adj a v) (huv_ne : u ≠ v) (_huv_nadj : ¬ H.Adj u v)
    (hdeg : ∀ x, H.Adj a x → x = u ∨ x = v)
    (hba : b ≠ a) (hbu : b ≠ u) (hbv : b ≠ v)
    (h3' : (H.contractEdgeSubtype v a).IsVertexConnected 3) :
    (paAddEdge H a b).IsVertexConnected 3 := by
  classical
  cases nonempty_fintype W
  let H₁ := paAddEdge H a b
  let H' := H.contractEdgeSubtype v a
  rw [isVertexConnected_three_iff_card]
  refine ⟨?_, fun S hS ↦ ?_⟩
  · have h4 : 4 ≤ Nat.card {t : W // t ≠ a} := h3'.add_one_le_natCard (n := 3)
    have hcard := natCard_subtype_ne_add_one a
    rw [Nat.card_eq_fintype_card] at hcard
    rw [Nat.card_eq_fintype_card] at h4
    have hcard' : Fintype.card {t : W // t ≠ a} + 1 = Fintype.card W := by
      simpa [Nat.card_eq_fintype_card] using hcard
    omega
  · by_cases haS : a ∈ S
    · -- S' = S \ {a} has card ≤ 1; H'.induce S'ᶜ is 2-connected, delete edge u'-v'
      let S' : Finset {t : W // t ≠ a} := Finset.univ.filter fun x ↦ x.1 ∈ S
      have hS'_card : S'.card ≤ 1 := by
        have hsub : insert a (S'.image Subtype.val) ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact haS
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
            exact (Finset.mem_filter.mp hy).2
        have hnot : a ∉ S'.image Subtype.val := by
          intro h; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h; exact y.2 hy
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ Subtype.val_injective] at hc
        omega
      have h2' : (H'.induce ((S' : Set {t : W // t ≠ a})ᶜ)).IsVertexConnected 2 :=
        isVertexConnected_two_induce_compl_of_encard_le_one h3'
          (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hS'_card)
      let liftV : ((S' : Set {t : W // t ≠ a})ᶜ : Set _) →
          ((S : Set W)ᶜ : Set W) := fun p ↦
        ⟨p.1.1, fun h ↦ p.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
      have hconn_del : ∀ (p q : ((S' : Set {t : W // t ≠ a})ᶜ : Set _)),
          (H₁.induce ((S : Set W)ᶜ)).Reachable (liftV p) (liftV q) := by
        intro p q
        have hstep : ∀ (r₁ r₂ : ((S' : Set {t : W // t ≠ a})ᶜ : Set _)),
            H'.Adj r₁.1 r₂.1 → ¬ (r₁.1.1 = u ∧ r₂.1.1 = v) →
            ¬ (r₁.1.1 = v ∧ r₂.1.1 = u) → H₁.Adj r₁.1.1 r₂.1.1 := by
          intro r₁ r₂ hadj h1 h2
          rw [paAddEdge_adj_iff hba.symm]
          left
          rw [contractVertex_adj_iff] at hadj
          rcases hadj.2 with hG | ⟨hr1v, har2⟩ | ⟨hr2v, hr1a⟩
          · exact hG
          · rcases hdeg r₂.1.1 har2 with hr2u | hr2v'
            · exact (h2 ⟨hr1v, hr2u⟩).elim
            · exact (hadj.1 (Subtype.ext (hr1v.trans hr2v'.symm))).elim
          · rcases hdeg r₁.1.1 hr1a.symm with hr1u | hr1v'
            · exact (h1 ⟨hr1u, hr2v⟩).elim
            · exact (hadj.1 (Subtype.ext (hr1v'.trans hr2v.symm))).elim
        by_cases huv_in : (⟨u, hu.ne.symm⟩ : {t : W // t ≠ a}) ∉ S' ∧
            (⟨v, hv.ne.symm⟩ : {t : W // t ≠ a}) ∉ S'
        · have hdel := connected_deleteEdge_of_isVertexConnected_two h2'
            ⟨⟨u, hu.ne.symm⟩, huv_in.1⟩ ⟨⟨v, hv.ne.symm⟩, huv_in.2⟩
          exact reachable_map_of_step liftV (fun {r₁ r₂} hadj ↦ by
            rw [deleteEdges_adj] at hadj
            have hne1 : ¬ (r₁.1.1 = u ∧ r₂.1.1 = v) := by
              rintro ⟨h1, h2⟩; apply hadj.2
              rw [Set.mem_singleton_iff, Sym2.eq_iff]
              exact Or.inl ⟨Subtype.ext (Subtype.ext h1), Subtype.ext (Subtype.ext h2)⟩
            have hne2 : ¬ (r₁.1.1 = v ∧ r₂.1.1 = u) := by
              rintro ⟨h1, h2⟩; apply hadj.2
              rw [Set.mem_singleton_iff, Sym2.eq_iff]
              exact Or.inr ⟨Subtype.ext (Subtype.ext h1), Subtype.ext (Subtype.ext h2)⟩
            exact Adj.reachable (hstep r₁ r₂ hadj.1 hne1 hne2)) (hdel p q)
        · exact reachable_map_of_step liftV (fun {r₁ r₂} hadj ↦ by
            have hne1 : ¬ (r₁.1.1 = u ∧ r₂.1.1 = v) := by
              rintro ⟨h1, h2⟩
              have hr1 : r₁.1 = ⟨u, hu.ne.symm⟩ := Subtype.ext h1
              have hr2 : r₂.1 = ⟨v, hv.ne.symm⟩ := Subtype.ext h2
              exact huv_in ⟨fun hm ↦ r₁.2 (hr1 ▸ hm), fun hm ↦ r₂.2 (hr2 ▸ hm)⟩
            have hne2 : ¬ (r₁.1.1 = v ∧ r₂.1.1 = u) := by
              rintro ⟨h1, h2⟩
              have hr1 : r₁.1 = ⟨v, hv.ne.symm⟩ := Subtype.ext h1
              have hr2 : r₂.1 = ⟨u, hu.ne.symm⟩ := Subtype.ext h2
              exact huv_in ⟨fun hm ↦ r₂.2 (hr2 ▸ hm), fun hm ↦ r₁.2 (hr1 ▸ hm)⟩
            exact Adj.reachable (hstep r₁ r₂ hadj hne1 hne2)) ((h2'.connected (by decide)) p q)
      have hne_c : Nonempty ((S : Set W)ᶜ : Set W) := by
        obtain ⟨x⟩ := (h2'.connected (by decide)).nonempty
        exact ⟨liftV x⟩
      refine { preconnected := fun x y ↦ ?_, nonempty := hne_c }
      have hxa : x.1 ≠ a := fun h ↦ x.2 (h ▸ haS)
      have hya : y.1 ≠ a := fun h ↦ y.2 (h ▸ haS)
      exact hconn_del ⟨⟨x.1, hxa⟩, fun h ↦ x.2 (Finset.mem_filter.mp h).2⟩
        ⟨⟨y.1, hya⟩, fun h ↦ y.2 (Finset.mem_filter.mp h).2⟩
    · -- a ∉ S: S' = S has card ≤ 2, so H'.induce S'ᶜ is connected, lift via u - a - v!
      let S' : Finset {t : W // t ≠ a} := Finset.univ.filter fun x ↦ x.1 ∈ S
      have hS'_card : S'.card ≤ 2 := by
        have hsub : S'.image Subtype.val ⊆ S := fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hy).2
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
        omega
      have hconn' := ((isVertexConnected_three_iff_card H').mp h3').2 S' hS'_card
      let liftV : ((S' : Set {t : W // t ≠ a})ᶜ : Set _) →
          ((S : Set W)ᶜ : Set W) := fun p ↦
        ⟨p.1.1, fun h ↦ p.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
      have hlift : ∀ (x y : ((S : Set W)ᶜ : Set W)), x.1 ≠ a → y.1 ≠ a →
          (H₁.induce (S : Set W)ᶜ).Reachable x y := by
        intro x y hxa hya
        exact reachable_map_of_step liftV (fun {r₁ r₂} hadj ↦ by
          change H'.Adj r₁.1 r₂.1 at hadj
          rw [contractVertex_adj_iff] at hadj
          rcases hadj.2 with hG | ⟨hr1v, har2⟩ | ⟨hr2v, hr1a⟩
          · exact Adj.reachable ((paAddEdge_adj_iff hba.symm).mpr (Or.inl hG))
          · exact (Adj.reachable (G := H₁.induce (S : Set W)ᶜ)
              (u := liftV r₁) (v := ⟨a, haS⟩)
              ((paAddEdge_adj_iff hba.symm).mpr
                (Or.inl (show H.Adj r₁.1.1 a from hr1v.symm ▸ hv.symm)))).trans
              (Adj.reachable (G := H₁.induce (S : Set W)ᶜ)
                (u := ⟨a, haS⟩) (v := liftV r₂)
                ((paAddEdge_adj_iff hba.symm).mpr (Or.inl har2)))
          · exact (Adj.reachable (G := H₁.induce (S : Set W)ᶜ)
              (u := liftV r₁) (v := ⟨a, haS⟩)
              ((paAddEdge_adj_iff hba.symm).mpr (Or.inl hr1a))).trans
              (Adj.reachable (G := H₁.induce (S : Set W)ᶜ)
                (u := ⟨a, haS⟩) (v := liftV r₂)
                ((paAddEdge_adj_iff hba.symm).mpr
                  (Or.inl (show H.Adj a r₂.1.1 from hr2v.symm ▸ hv)))))
          (hconn' ⟨⟨x.1, hxa⟩, fun h ↦ x.2 (Finset.mem_filter.mp h).2⟩
            ⟨⟨y.1, hya⟩, fun h ↦ y.2 (Finset.mem_filter.mp h).2⟩)
      -- a has 3 distinct neighbors u, v, b in H₁, while S.card ≤ 2, so one is outside S!
      have hex_nb : ∃ z : W, z ≠ a ∧ z ∉ S ∧ H₁.Adj a z := by
        have hsub : ¬ (({u, v, b} : Finset W) ⊆ S) := by
          intro h
          have hc := Finset.card_le_card h
          have hcard3 : ({u, v, b} : Finset W).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hbv.symm]
            simp [huv_ne, hbu.symm]
          omega
        obtain ⟨z, hz3, hzS⟩ := Finset.not_subset.mp hsub
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz3
        rcases hz3 with hzu | hzv | hzb
        · exact ⟨u, hu.ne.symm, hzu ▸ hzS, (paAddEdge_adj_iff hba.symm).mpr (Or.inl hu)⟩
        · exact ⟨v, hv.ne.symm, hzv ▸ hzS, (paAddEdge_adj_iff hba.symm).mpr (Or.inl hv)⟩
        · exact ⟨b, hba, hzb ▸ hzS,
            (paAddEdge_adj_iff hba.symm).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      obtain ⟨z, hza, hzS, haz⟩ := hex_nb
      have hreach_a : (H₁.induce (S : Set W)ᶜ).Reachable ⟨a, haS⟩ ⟨z, hzS⟩ :=
        Adj.reachable (G := H₁.induce (S : Set W)ᶜ) (u := ⟨a, haS⟩) (v := ⟨z, hzS⟩) haz
      refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨a, haS⟩⟩ }
      by_cases hxa : x.1 = a <;> by_cases hya : y.1 = a
      · have : x = y := Subtype.ext (hxa.trans hya.symm); rw [this]
      · have hx : x = ⟨a, haS⟩ := Subtype.ext hxa
        rw [hx]; exact hreach_a.trans (hlift ⟨z, hzS⟩ y hza hya)
      · have hy : y = ⟨a, haS⟩ := Subtype.ext hya
        rw [hy]; exact (hlift x ⟨z, hzS⟩ hxa hza).trans hreach_a.symm
      · exact hlift x y hxa hya

/-- Subcase 2c: subdividing two distinct edges of a 3-connected graph at `a` and `b` and adding
the edge `a ~ b` produces a 3-vertex-connected graph. -/
lemma isVertexConnected_three_of_subdiv_two_addEdge {H : SimpleGraph W} [Finite W]
    {a u₁ v₁ b u₂ v₂ : W} (hab : a ≠ b)
    (hu₁ : H.Adj a u₁) (hv₁ : H.Adj a v₁) (huv₁_ne : u₁ ≠ v₁)
    (_huv₁_nadj : ¬ H.Adj u₁ v₁) (hdeg₁ : ∀ x, H.Adj a x → x = u₁ ∨ x = v₁)
    (hu₂ : H.Adj b u₂) (hv₂ : H.Adj b v₂) (huv₂_ne : u₂ ≠ v₂)
    (_huv₂_nadj : ¬ H.Adj u₂ v₂) (hdeg₂ : ∀ x, H.Adj b x → x = u₂ ∨ x = v₂)
    (hba_nadj : ¬ H.Adj a b)
    (hpair_ne : s(u₁, v₁) ≠ s(u₂, v₂))
    (h3'' : ((H.contractEdgeSubtype v₁ a).contractEdgeSubtype
      ⟨v₂, fun h ↦ hba_nadj (h ▸ hv₂.symm)⟩ ⟨b, hab.symm⟩).IsVertexConnected 3) :
    (paAddEdge H a b).IsVertexConnected 3 := by
  classical
  cases nonempty_fintype W
  let H₁ := paAddEdge H a b
  let Ha := H.contractEdgeSubtype v₁ a
  have hba : b ≠ a := hab.symm
  have hv₂a : v₂ ≠ a := fun h ↦ hba_nadj (h ▸ hv₂.symm)
  have hu₂a : u₂ ≠ a := fun h ↦ hba_nadj (h ▸ hu₂.symm)
  have hv₁b : v₁ ≠ b := fun h ↦ hba_nadj (h ▸ hv₁)
  have hu₁b : u₁ ≠ b := fun h ↦ hba_nadj (h ▸ hu₁)
  let W'' := {t : {s : W // s ≠ a} // t ≠ ⟨b, hba⟩}
  let H'' := Ha.contractEdgeSubtype ⟨v₂, hv₂a⟩ ⟨b, hba⟩
  have hH''_step : ∀ (p q : W''), H''.Adj p q →
      H.Adj p.1.1 q.1.1 ∨
        (p.1.1 = u₁ ∧ q.1.1 = v₁) ∨ (p.1.1 = v₁ ∧ q.1.1 = u₁) ∨
        (p.1.1 = u₂ ∧ q.1.1 = v₂) ∨ (p.1.1 = v₂ ∧ q.1.1 = u₂) := by
    intro p q hpq
    rw [contractVertex_adj_iff] at hpq
    rcases hpq.2 with hHa | ⟨hpv2, hbq⟩ | ⟨hqv2, hpb⟩
    · rw [contractVertex_adj_iff] at hHa
      rcases hHa.2 with hG | ⟨hpv1, haq⟩ | ⟨hqv1, hpa⟩
      · exact Or.inl hG
      · rcases hdeg₁ q.1.1 haq with hqu1 | hqv1
        · exact Or.inr (Or.inr (Or.inl ⟨hpv1, hqu1⟩))
        · exact (hHa.1 (Subtype.ext (hpv1.trans hqv1.symm))).elim
      · rcases hdeg₁ p.1.1 hpa.symm with hpu1 | hpv1
        · exact Or.inr (Or.inl ⟨hpu1, hqv1⟩)
        · exact (hHa.1 (Subtype.ext (hpv1.trans hqv1.symm))).elim
    · rw [contractVertex_adj_iff] at hbq
      rcases hbq.2 with hG | ⟨hbv1, _⟩ | ⟨_, hba'⟩
      · rcases hdeg₂ q.1.1 hG with hqu2 | hqv2
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨congrArg Subtype.val hpv2, hqu2⟩)))
        · exact (hpq.1 (Subtype.ext (Subtype.ext
            ((congrArg Subtype.val hpv2).trans hqv2.symm)))).elim
      · exact (hv₁b hbv1.symm).elim
      · exact (hba_nadj hba'.symm).elim
    · rw [contractVertex_adj_iff] at hpb
      rcases hpb.2 with hG | ⟨_, hab'⟩ | ⟨hbv1, _⟩
      · rcases hdeg₂ p.1.1 hG.symm with hpu2 | hpv2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpu2, congrArg Subtype.val hqv2⟩)))
        · exact (hpq.1 (Subtype.ext (Subtype.ext
            (hpv2.trans (congrArg Subtype.val hqv2).symm)))).elim
      · exact (hba_nadj hab').elim
      · exact (hv₁b hbv1.symm).elim
  let mkV : ∀ (x : W), x ≠ a → x ≠ b → W'' :=
    fun x hxa hxb ↦ ⟨⟨x, hxa⟩, fun h ↦ hxb (congrArg Subtype.val h)⟩
  rw [isVertexConnected_three_iff_card]
  refine ⟨?_, fun S hS ↦ ?_⟩
  · have h4 : 4 ≤ Nat.card {t : {s : W // s ≠ a} // t ≠ ⟨b, hba⟩} :=
      h3''.add_one_le_natCard (n := 3)
    have hc1 := natCard_subtype_ne_add_one (⟨b, hba⟩ : {s : W // s ≠ a})
    have hc2 := natCard_subtype_ne_add_one a
    simp only [Nat.card_eq_fintype_card] at h4 hc1 hc2
    omega
  · by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
    · have hSab : S = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hab]; omega
      let u1'' := mkV u₁ hu₁.ne.symm hu₁b
      let v1'' := mkV v₁ hv₁.ne.symm hv₁b
      let u2'' := mkV u₂ hu₂a hu₂.ne.symm
      let v2'' := mkV v₂ hv₂a hv₂.ne.symm
      have hdel := connected_deleteTwoEdges_of_isVertexConnected_three h3'' u1'' v1'' u2'' v2''
      let liftSab : W'' → ((S : Set W)ᶜ : Set W) := fun r ↦
        ⟨r.1.1, by
          rw [hSab, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h)
          · exact r.1.2 h
          · exact r.2 (Subtype.ext h)⟩
      have hne_c : Nonempty ((S : Set W)ᶜ : Set W) := by
        obtain ⟨x⟩ := hdel.nonempty
        exact ⟨liftSab x⟩
      refine { preconnected := fun x y ↦ ?_, nonempty := hne_c }
      have hxa : x.1 ≠ a := fun h ↦ x.2 (h ▸ haS)
      have hxb : x.1 ≠ b := fun h ↦ x.2 (h ▸ hbS)
      have hya : y.1 ≠ a := fun h ↦ y.2 (h ▸ haS)
      have hyb : y.1 ≠ b := fun h ↦ y.2 (h ▸ hbS)
      exact reachable_map_of_step liftSab (fun {r₁ r₂} hadj ↦ by
        rw [deleteEdges_adj] at hadj
        have hadjG : H.Adj r₁.1.1 r₂.1.1 := by
          rcases hH''_step r₁ r₂ hadj.1 with
            hG | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hG
          · exfalso; apply hadj.2; left; rw [Sym2.eq_iff]
            exact Or.inl ⟨Subtype.ext (Subtype.ext h1), Subtype.ext (Subtype.ext h2)⟩
          · exfalso; apply hadj.2; left; rw [Sym2.eq_iff]
            exact Or.inr ⟨Subtype.ext (Subtype.ext h1), Subtype.ext (Subtype.ext h2)⟩
          · exfalso; apply hadj.2; right; rw [Set.mem_singleton_iff, Sym2.eq_iff]
            exact Or.inl ⟨Subtype.ext (Subtype.ext h1), Subtype.ext (Subtype.ext h2)⟩
          · exfalso; apply hadj.2; right; rw [Set.mem_singleton_iff, Sym2.eq_iff]
            exact Or.inr ⟨Subtype.ext (Subtype.ext h1), Subtype.ext (Subtype.ext h2)⟩
        exact Adj.reachable ((paAddEdge_adj_iff hab).mpr (Or.inl hadjG)))
        (hdel (mkV x.1 hxa hxb) (mkV y.1 hya hyb))
    · let S'' : Finset W'' := Finset.univ.filter fun x ↦ x.1.1 ∈ S
      have hS''_card : S''.card ≤ 1 := by
        have hsub : insert a (S''.image (fun x ↦ x.1.1)) ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact haS
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
            exact (Finset.mem_filter.mp hy).2
        have hnot : a ∉ S''.image (fun x ↦ x.1.1) := by
          intro h; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h; exact y.1.2 hy
        have hinj : Function.Injective (fun x : W'' ↦ x.1.1) :=
          fun _ _ h ↦ Subtype.ext (Subtype.ext h)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj] at hc
        omega
      have h2'' : (H''.induce ((S'' : Set W'')ᶜ)).IsVertexConnected 2 :=
        isVertexConnected_two_induce_compl_of_encard_le_one h3''
          (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hS''_card)
      let liftV : ((S'' : Set W'')ᶜ : Set W'') → ((S : Set W)ᶜ : Set W) := fun r ↦
        ⟨r.1.1.1, fun h ↦ r.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
      have hstep_lift : ∀ (r₁ r₂ : ((S'' : Set W'')ᶜ : Set W'')), H''.Adj r₁.1 r₂.1 →
          ¬ (r₁.1.1.1 = u₁ ∧ r₂.1.1.1 = v₁) →
          ¬ (r₁.1.1.1 = v₁ ∧ r₂.1.1.1 = u₁) →
          (H₁.induce (S : Set W)ᶜ).Reachable (liftV r₁) (liftV r₂) := by
        intro r₁ r₂ hadj hne1 hne2
        have mkR : ∀ {p q : ((S : Set W)ᶜ : Set W)}, H.Adj p.1 q.1 →
            (H₁.induce (S : Set W)ᶜ).Reachable p q := fun hadj ↦
          Adj.reachable ((paAddEdge_adj_iff hab).mpr (Or.inl hadj))
        rcases hH''_step r₁.1 r₂.1 hadj with hG | h1 | h2 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mkR hG
        · exact (hne1 h1).elim
        · exact (hne2 h2).elim
        · exact (mkR (p := liftV r₁) (q := ⟨b, hbS⟩)
              (by change H.Adj r₁.1.1.1 b; rw [h1]; exact hu₂.symm)).trans
            (mkR (p := ⟨b, hbS⟩) (q := liftV r₂)
              (by change H.Adj b r₂.1.1.1; rw [h2]; exact hv₂))
        · exact (mkR (p := liftV r₁) (q := ⟨b, hbS⟩)
              (by change H.Adj r₁.1.1.1 b; rw [h1]; exact hv₂.symm)).trans
            (mkR (p := ⟨b, hbS⟩) (q := liftV r₂)
              (by change H.Adj b r₂.1.1.1; rw [h2]; exact hu₂))
      have hconn_rest : ∀ (x y : ((S : Set W)ᶜ : Set W)), x.1 ≠ b → y.1 ≠ b →
          (H₁.induce (S : Set W)ᶜ).Reachable x y := by
        intro x y hxb hyb
        have hxa : x.1 ≠ a := fun h ↦ x.2 (h ▸ haS)
        have hya : y.1 ≠ a := fun h ↦ y.2 (h ▸ haS)
        let px : ((S'' : Set W'')ᶜ : Set W'') :=
          ⟨mkV x.1 hxa hxb, fun h ↦ x.2 (Finset.mem_filter.mp h).2⟩
        let py : ((S'' : Set W'')ᶜ : Set W'') :=
          ⟨mkV y.1 hya hyb, fun h ↦ y.2 (Finset.mem_filter.mp h).2⟩
        by_cases huv1 :
            mkV u₁ hu₁.ne.symm hu₁b ∉ S'' ∧ mkV v₁ hv₁.ne.symm hv₁b ∉ S''
        · have hdel := connected_deleteEdge_of_isVertexConnected_two h2''
            ⟨mkV u₁ hu₁.ne.symm hu₁b, huv1.1⟩ ⟨mkV v₁ hv₁.ne.symm hv₁b, huv1.2⟩
          exact reachable_map_of_step liftV (fun {r₁ r₂} hadj ↦ by
            rw [deleteEdges_adj] at hadj
            have hne1 : ¬ (r₁.1.1.1 = u₁ ∧ r₂.1.1.1 = v₁) := by
              rintro ⟨h1, h2⟩; apply hadj.2; rw [Set.mem_singleton_iff, Sym2.eq_iff]
              exact Or.inl ⟨Subtype.ext (Subtype.ext (Subtype.ext h1)),
                Subtype.ext (Subtype.ext (Subtype.ext h2))⟩
            have hne2 : ¬ (r₁.1.1.1 = v₁ ∧ r₂.1.1.1 = u₁) := by
              rintro ⟨h1, h2⟩; apply hadj.2; rw [Set.mem_singleton_iff, Sym2.eq_iff]
              exact Or.inr ⟨Subtype.ext (Subtype.ext (Subtype.ext h1)),
                Subtype.ext (Subtype.ext (Subtype.ext h2))⟩
            exact hstep_lift r₁ r₂ hadj.1 hne1 hne2) (hdel px py)
        · exact reachable_map_of_step liftV (fun {r₁ r₂} hadj ↦ by
            have hne1 : ¬ (r₁.1.1.1 = u₁ ∧ r₂.1.1.1 = v₁) := by
              rintro ⟨h1, h2⟩
              have hr1 : r₁.1 = mkV u₁ hu₁.ne.symm hu₁b := Subtype.ext (Subtype.ext h1)
              have hr2 : r₂.1 = mkV v₁ hv₁.ne.symm hv₁b := Subtype.ext (Subtype.ext h2)
              exact huv1 ⟨fun hm ↦ r₁.2 (hr1 ▸ hm), fun hm ↦ r₂.2 (hr2 ▸ hm)⟩
            have hne2 : ¬ (r₁.1.1.1 = v₁ ∧ r₂.1.1.1 = u₁) := by
              rintro ⟨h1, h2⟩
              have hr1 : r₁.1 = mkV v₁ hv₁.ne.symm hv₁b := Subtype.ext (Subtype.ext h1)
              have hr2 : r₂.1 = mkV u₁ hu₁.ne.symm hu₁b := Subtype.ext (Subtype.ext h2)
              exact huv1 ⟨fun hm ↦ r₂.2 (hr2 ▸ hm), fun hm ↦ r₁.2 (hr1 ▸ hm)⟩
            exact hstep_lift r₁ r₂ hadj hne1 hne2) ((h2''.connected (by decide)) px py)
      have hex_nb : ∃ z : W, z ≠ b ∧ z ∉ S ∧ H₁.Adj b z := by
        have hsub : ¬ (({u₂, v₂, a} : Finset W) ⊆ S) := by
          intro h; have hc := Finset.card_le_card h
          have hcard3 : ({u₂, v₂, a} : Finset W).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hv₂a]
            simp [huv₂_ne, hu₂a]
          omega
        obtain ⟨z, hz3, hzS⟩ := Finset.not_subset.mp hsub
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz3
        rcases hz3 with hzu | hzv | hza
        · exact ⟨u₂, hu₂.ne.symm, hzu ▸ hzS,
            (paAddEdge_adj_iff hab).mpr (Or.inl hu₂)⟩
        · exact ⟨v₂, hv₂.ne.symm, hzv ▸ hzS,
            (paAddEdge_adj_iff hab).mpr (Or.inl hv₂)⟩
        · exact (hzS (hza ▸ haS)).elim
      obtain ⟨z, hzb, hzS, hbz⟩ := hex_nb
      have hreach_b : (H₁.induce (S : Set W)ᶜ).Reachable ⟨b, hbS⟩ ⟨z, hzS⟩ :=
        Adj.reachable (G := H₁.induce (S : Set W)ᶜ) (u := ⟨b, hbS⟩) (v := ⟨z, hzS⟩) hbz
      refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨b, hbS⟩⟩ }
      by_cases hxb : x.1 = b <;> by_cases hyb : y.1 = b
      · have : x = y := Subtype.ext (hxb.trans hyb.symm); rw [this]
      · have hx : x = ⟨b, hbS⟩ := Subtype.ext hxb
        rw [hx]; exact hreach_b.trans (hconn_rest ⟨z, hzS⟩ y hzb hyb)
      · have hy : y = ⟨b, hbS⟩ := Subtype.ext hyb
        rw [hy]; exact (hconn_rest x ⟨z, hzS⟩ hxb hzb).trans hreach_b.symm
      · exact hconn_rest x y hxb hyb
    · let S'' : Finset W'' := Finset.univ.filter fun x ↦ x.1.1 ∈ S
      have hS''_card : S''.card ≤ 1 := by
        have hsub : insert b (S''.image (fun x ↦ x.1.1)) ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hbS
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
            exact (Finset.mem_filter.mp hy).2
        have hnot : b ∉ S''.image (fun x ↦ x.1.1) := by
          intro h; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h; exact y.2 (Subtype.ext hy)
        have hinj : Function.Injective (fun x : W'' ↦ x.1.1) :=
          fun _ _ h ↦ Subtype.ext (Subtype.ext h)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj] at hc
        omega
      have h2'' : (H''.induce ((S'' : Set W'')ᶜ)).IsVertexConnected 2 :=
        isVertexConnected_two_induce_compl_of_encard_le_one h3''
          (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hS''_card)
      let liftV : ((S'' : Set W'')ᶜ : Set W'') → ((S : Set W)ᶜ : Set W) := fun r ↦
        ⟨r.1.1.1, fun h ↦ r.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
      have hstep_lift : ∀ (r₁ r₂ : ((S'' : Set W'')ᶜ : Set W'')), H''.Adj r₁.1 r₂.1 →
          ¬ (r₁.1.1.1 = u₂ ∧ r₂.1.1.1 = v₂) →
          ¬ (r₁.1.1.1 = v₂ ∧ r₂.1.1.1 = u₂) →
          (H₁.induce (S : Set W)ᶜ).Reachable (liftV r₁) (liftV r₂) := by
        intro r₁ r₂ hadj hne1 hne2
        have mkR : ∀ {p q : ((S : Set W)ᶜ : Set W)}, H.Adj p.1 q.1 →
            (H₁.induce (S : Set W)ᶜ).Reachable p q := fun hadj ↦
          Adj.reachable ((paAddEdge_adj_iff hab).mpr (Or.inl hadj))
        rcases hH''_step r₁.1 r₂.1 hadj with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 | h2
        · exact mkR hG
        · exact (mkR (p := liftV r₁) (q := ⟨a, haS⟩)
              (by change H.Adj r₁.1.1.1 a; rw [h1]; exact hu₁.symm)).trans
            (mkR (p := ⟨a, haS⟩) (q := liftV r₂)
              (by change H.Adj a r₂.1.1.1; rw [h2]; exact hv₁))
        · exact (mkR (p := liftV r₁) (q := ⟨a, haS⟩)
              (by change H.Adj r₁.1.1.1 a; rw [h1]; exact hv₁.symm)).trans
            (mkR (p := ⟨a, haS⟩) (q := liftV r₂)
              (by change H.Adj a r₂.1.1.1; rw [h2]; exact hu₁))
        · exact (hne1 h1).elim
        · exact (hne2 h2).elim
      have hconn_rest : ∀ (x y : ((S : Set W)ᶜ : Set W)), x.1 ≠ a → y.1 ≠ a →
          (H₁.induce (S : Set W)ᶜ).Reachable x y := by
        intro x y hxa hya
        have hxb : x.1 ≠ b := fun h ↦ x.2 (h ▸ hbS)
        have hyb : y.1 ≠ b := fun h ↦ y.2 (h ▸ hbS)
        let px : ((S'' : Set W'')ᶜ : Set W'') :=
          ⟨mkV x.1 hxa hxb, fun h ↦ x.2 (Finset.mem_filter.mp h).2⟩
        let py : ((S'' : Set W'')ᶜ : Set W'') :=
          ⟨mkV y.1 hya hyb, fun h ↦ y.2 (Finset.mem_filter.mp h).2⟩
        by_cases huv2 :
            mkV u₂ hu₂a hu₂.ne.symm ∉ S'' ∧ mkV v₂ hv₂a hv₂.ne.symm ∉ S''
        · have hdel := connected_deleteEdge_of_isVertexConnected_two h2''
            ⟨mkV u₂ hu₂a hu₂.ne.symm, huv2.1⟩ ⟨mkV v₂ hv₂a hv₂.ne.symm, huv2.2⟩
          exact reachable_map_of_step liftV (fun {r₁ r₂} hadj ↦ by
            rw [deleteEdges_adj] at hadj
            have hne1 : ¬ (r₁.1.1.1 = u₂ ∧ r₂.1.1.1 = v₂) := by
              rintro ⟨h1, h2⟩; apply hadj.2; rw [Set.mem_singleton_iff, Sym2.eq_iff]
              exact Or.inl ⟨Subtype.ext (Subtype.ext (Subtype.ext h1)),
                Subtype.ext (Subtype.ext (Subtype.ext h2))⟩
            have hne2 : ¬ (r₁.1.1.1 = v₂ ∧ r₂.1.1.1 = u₂) := by
              rintro ⟨h1, h2⟩; apply hadj.2; rw [Set.mem_singleton_iff, Sym2.eq_iff]
              exact Or.inr ⟨Subtype.ext (Subtype.ext (Subtype.ext h1)),
                Subtype.ext (Subtype.ext (Subtype.ext h2))⟩
            exact hstep_lift r₁ r₂ hadj.1 hne1 hne2) (hdel px py)
        · exact reachable_map_of_step liftV (fun {r₁ r₂} hadj ↦ by
            have hne1 : ¬ (r₁.1.1.1 = u₂ ∧ r₂.1.1.1 = v₂) := by
              rintro ⟨h1, h2⟩
              have hr1 : r₁.1 = mkV u₂ hu₂a hu₂.ne.symm := Subtype.ext (Subtype.ext h1)
              have hr2 : r₂.1 = mkV v₂ hv₂a hv₂.ne.symm := Subtype.ext (Subtype.ext h2)
              exact huv2 ⟨fun hm ↦ r₁.2 (hr1 ▸ hm), fun hm ↦ r₂.2 (hr2 ▸ hm)⟩
            have hne2 : ¬ (r₁.1.1.1 = v₂ ∧ r₂.1.1.1 = u₂) := by
              rintro ⟨h1, h2⟩
              have hr1 : r₁.1 = mkV v₂ hv₂a hv₂.ne.symm := Subtype.ext (Subtype.ext h1)
              have hr2 : r₂.1 = mkV u₂ hu₂a hu₂.ne.symm := Subtype.ext (Subtype.ext h2)
              exact huv2 ⟨fun hm ↦ r₂.2 (hr2 ▸ hm), fun hm ↦ r₁.2 (hr1 ▸ hm)⟩
            exact hstep_lift r₁ r₂ hadj hne1 hne2) ((h2''.connected (by decide)) px py)
      have hex_nb : ∃ z : W, z ≠ a ∧ z ∉ S ∧ H₁.Adj a z := by
        have hsub : ¬ (({u₁, v₁, b} : Finset W) ⊆ S) := by
          intro h; have hc := Finset.card_le_card h
          have hcard3 : ({u₁, v₁, b} : Finset W).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hv₁b]
            simp [huv₁_ne, hu₁b]
          omega
        obtain ⟨z, hz3, hzS⟩ := Finset.not_subset.mp hsub
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz3
        rcases hz3 with hzu | hzv | hzb
        · exact ⟨u₁, hu₁.ne.symm, hzu ▸ hzS,
            (paAddEdge_adj_iff hab).mpr (Or.inl hu₁)⟩
        · exact ⟨v₁, hv₁.ne.symm, hzv ▸ hzS,
            (paAddEdge_adj_iff hab).mpr (Or.inl hv₁)⟩
        · exact (hzS (hzb ▸ hbS)).elim
      obtain ⟨z, hza, hzS, haz⟩ := hex_nb
      have hreach_a : (H₁.induce (S : Set W)ᶜ).Reachable ⟨a, haS⟩ ⟨z, hzS⟩ :=
        Adj.reachable (G := H₁.induce (S : Set W)ᶜ) (u := ⟨a, haS⟩) (v := ⟨z, hzS⟩) haz
      refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨a, haS⟩⟩ }
      by_cases hxa : x.1 = a <;> by_cases hya : y.1 = a
      · have : x = y := Subtype.ext (hxa.trans hya.symm); rw [this]
      · have hx : x = ⟨a, haS⟩ := Subtype.ext hxa
        rw [hx]; exact hreach_a.trans (hconn_rest ⟨z, hzS⟩ y hza hya)
      · have hy : y = ⟨a, haS⟩ := Subtype.ext hya
        rw [hy]; exact (hconn_rest x ⟨z, hzS⟩ hxa hza).trans hreach_a.symm
      · exact hconn_rest x y hxa hya
    · let S'' : Finset W'' := Finset.univ.filter fun x ↦ x.1.1 ∈ S
      have hS''_card : S''.card ≤ 2 := by
        have hsub : S''.image (fun x ↦ x.1.1) ⊆ S := fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hy).2
        have hinj : Function.Injective (fun x : W'' ↦ x.1.1) :=
          fun _ _ h ↦ Subtype.ext (Subtype.ext h)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj] at hc
        omega
      have hconn'' := ((isVertexConnected_three_iff_card H'').mp h3'').2 S'' hS''_card
      let liftV : ((S'' : Set W'')ᶜ : Set W'') → ((S : Set W)ᶜ : Set W) := fun r ↦
        ⟨r.1.1.1, fun h ↦ r.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
      have hlift : ∀ (x y : ((S : Set W)ᶜ : Set W)),
          x.1 ≠ a → x.1 ≠ b → y.1 ≠ a → y.1 ≠ b →
          (H₁.induce (S : Set W)ᶜ).Reachable x y := by
        intro x y hxa hxb hya hyb
        have mkR : ∀ {p q : ((S : Set W)ᶜ : Set W)}, H.Adj p.1 q.1 →
            (H₁.induce (S : Set W)ᶜ).Reachable p q := fun hadj ↦
          Adj.reachable ((paAddEdge_adj_iff hab).mpr (Or.inl hadj))
        exact reachable_map_of_step liftV (fun {r₁ r₂} hadj ↦ by
          rcases hH''_step r₁.1 r₂.1 hadj with
            hG | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact mkR hG
          · exact (mkR (p := liftV r₁) (q := ⟨a, haS⟩)
                (by change H.Adj r₁.1.1.1 a; rw [h1]; exact hu₁.symm)).trans
              (mkR (p := ⟨a, haS⟩) (q := liftV r₂)
                (by change H.Adj a r₂.1.1.1; rw [h2]; exact hv₁))
          · exact (mkR (p := liftV r₁) (q := ⟨a, haS⟩)
                (by change H.Adj r₁.1.1.1 a; rw [h1]; exact hv₁.symm)).trans
              (mkR (p := ⟨a, haS⟩) (q := liftV r₂)
                (by change H.Adj a r₂.1.1.1; rw [h2]; exact hu₁))
          · exact (mkR (p := liftV r₁) (q := ⟨b, hbS⟩)
                (by change H.Adj r₁.1.1.1 b; rw [h1]; exact hu₂.symm)).trans
              (mkR (p := ⟨b, hbS⟩) (q := liftV r₂)
                (by change H.Adj b r₂.1.1.1; rw [h2]; exact hv₂))
          · exact (mkR (p := liftV r₁) (q := ⟨b, hbS⟩)
                (by change H.Adj r₁.1.1.1 b; rw [h1]; exact hv₂.symm)).trans
              (mkR (p := ⟨b, hbS⟩) (q := liftV r₂)
                (by change H.Adj b r₂.1.1.1; rw [h2]; exact hu₂)))
          (hconn'' ⟨mkV x.1 hxa hxb, fun h ↦ x.2 (Finset.mem_filter.mp h).2⟩
            ⟨mkV y.1 hya hyb, fun h ↦ y.2 (Finset.mem_filter.mp h).2⟩)
      have hreach_ab : (H₁.induce (S : Set W)ᶜ).Reachable ⟨a, haS⟩ ⟨b, hbS⟩ :=
        Adj.reachable (G := H₁.induce (S : Set W)ᶜ) (u := ⟨a, haS⟩) (v := ⟨b, hbS⟩)
          ((paAddEdge_adj_iff hab).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hex_z : ∃ (z : W) (_ : z ≠ a) (_ : z ≠ b) (hzS : z ∉ S),
          (H₁.induce (S : Set W)ᶜ).Reachable ⟨a, haS⟩ ⟨z, hzS⟩ := by
        have hsub : ¬ (({u₁, v₁, u₂, v₂} : Finset W) ⊆ S) := by
          intro h
          have hc := Finset.card_le_card h
          have hcard3 : 3 ≤ ({u₁, v₁, u₂, v₂} : Finset W).card := by
            have hpair1 : ({u₁, v₁} : Finset W).card = 2 := Finset.card_pair huv₁_ne
            have hne_pair : ({u₁, v₁} : Finset W) ≠ {u₂, v₂} := by
              intro heq; apply hpair_ne
              have hu2m : u₂ ∈ ({u₁, v₁} : Finset W) := by rw [heq]; simp
              have hv2m : v₂ ∈ ({u₁, v₁} : Finset W) := by rw [heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu2m hv2m
              rcases hu2m with rfl | rfl <;> rcases hv2m with rfl | rfl
              · exact (huv₂_ne rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (huv₂_ne rfl).elim
            have hex' : ∃ t ∈ ({u₂, v₂} : Finset W), t ∉ ({u₁, v₁} : Finset W) := by
              by_contra hno; push Not at hno
              apply hne_pair
              exact (Finset.eq_of_subset_of_card_le hno
                (by rw [Finset.card_pair huv₁_ne, Finset.card_pair huv₂_ne])).symm
            obtain ⟨t, ht2, ht1⟩ := hex'
            have hsub' : insert t {u₁, v₁} ⊆ ({u₁, v₁, u₂, v₂} : Finset W) := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ht2 ⊢
              rcases hx with rfl | rfl | rfl
              · rcases ht2 with rfl | rfl <;> simp
              · simp
              · simp
            have := Finset.card_le_card hsub'
            rw [Finset.card_insert_of_notMem ht1, hpair1] at this
            exact this
          omega
        obtain ⟨z, hz4, hzS⟩ := Finset.not_subset.mp hsub
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
        rcases hz4 with hzu1 | hzv1 | hzu2 | hzv2
        · exact ⟨u₁, hu₁.ne.symm, hu₁b, hzu1 ▸ hzS,
            Adj.reachable (G := H₁.induce (S : Set W)ᶜ) (u := ⟨a, haS⟩)
              (v := ⟨u₁, hzu1 ▸ hzS⟩) ((paAddEdge_adj_iff hab).mpr (Or.inl hu₁))⟩
        · exact ⟨v₁, hv₁.ne.symm, hv₁b, hzv1 ▸ hzS,
            Adj.reachable (G := H₁.induce (S : Set W)ᶜ) (u := ⟨a, haS⟩)
              (v := ⟨v₁, hzv1 ▸ hzS⟩) ((paAddEdge_adj_iff hab).mpr (Or.inl hv₁))⟩
        · exact ⟨u₂, hu₂a, hu₂.ne.symm, hzu2 ▸ hzS, hreach_ab.trans
            (Adj.reachable (G := H₁.induce (S : Set W)ᶜ) (u := ⟨b, hbS⟩)
              (v := ⟨u₂, hzu2 ▸ hzS⟩) ((paAddEdge_adj_iff hab).mpr (Or.inl hu₂)))⟩
        · exact ⟨v₂, hv₂a, hv₂.ne.symm, hzv2 ▸ hzS, hreach_ab.trans
            (Adj.reachable (G := H₁.induce (S : Set W)ᶜ) (u := ⟨b, hbS⟩)
              (v := ⟨v₂, hzv2 ▸ hzS⟩) ((paAddEdge_adj_iff hab).mpr (Or.inl hv₂)))⟩
      obtain ⟨z, hza, hzb, hzS, hreach_az⟩ := hex_z
      have hto_z : ∀ x : ((S : Set W)ᶜ : Set W),
          (H₁.induce (S : Set W)ᶜ).Reachable x ⟨z, hzS⟩ := by
        intro x
        by_cases hxa : x.1 = a
        · have : x = ⟨a, haS⟩ := Subtype.ext hxa; rw [this]; exact hreach_az
        · by_cases hxb : x.1 = b
          · have : x = ⟨b, hbS⟩ := Subtype.ext hxb
            rw [this]; exact hreach_ab.symm.trans hreach_az
          · exact hlift x ⟨z, hzS⟩ hxa hxb hza hzb
      refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨a, haS⟩⟩ }
      exact (hto_z x).trans (hto_z y).symm

/-- **Adding an edge between two vertices not on a common branch path preserves
`IsSubdivThreeConn`.** -/
theorem IsSubdivThreeConn.addEdge_of_not_sameBranchPath {H : SimpleGraph W} [Finite W]
    (h : IsSubdivThreeConn H) {a b : W} (hab : a ≠ b) (hnsbp : ¬ H.SameBranchPath a b) :
    IsSubdivThreeConn (paAddEdge H a b) := by
  classical
  have hmain : ∀ (n : ℕ) {U : Type u} [Fintype U] {G : SimpleGraph U} [DecidableRel G.Adj],
      (Finset.univ.filter fun w : U ↦ G.degree w = 2).card = n →
      IsSubdivThreeConn G → ∀ {a b : U}, a ≠ b → ¬ G.SameBranchPath a b →
      IsSubdivThreeConn (paAddEdge G a b) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U _ G _ hn hsub a b hab hnsbp
      by_cases hex : ∃ w : U, G.degree w = 2 ∧ w ≠ a ∧ w ≠ b
      · obtain ⟨w, hdw, hwa, hwb⟩ := hex
        obtain ⟨u, v, hu, hv, huv_ne, hdeg⟩ := hasDegTwo_iff_degree_eq_two.mpr hdw
        have huv_nadj : ¬ G.Adj u v := hsub.not_adj_of_deg_two hu hv huv_ne hdeg
        have hsub' : IsSubdivThreeConn (G.contractEdgeSubtype v w) :=
          hsub.contractVertex_any hu hv huv_ne hdeg
        have hab_not_uv : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hnsbp ⟨Walk.cons hu.symm (Walk.cons hv Walk.nil),
              Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hv.ne]))
                (by simp [hu.ne.symm, huv_ne]),
              fun z hz hzu hzv ↦ by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl | rfl
                · exact (hzu rfl).elim
                · exact ⟨a, b, hu, hv, huv_ne, hdeg⟩
                · exact (hzv rfl).elim⟩
          · exact hnsbp ⟨Walk.cons hv.symm (Walk.cons hu Walk.nil),
              Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hu.ne]))
                (by simp [hv.ne.symm, huv_ne.symm]),
              fun z hz hzv hzu ↦ by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl | rfl
                · exact (hzv rfl).elim
                · exact ⟨b, a, hu, hv, huv_ne, hdeg⟩
                · exact (hzu rfl).elim⟩
        have hnsbp' : ¬ (G.contractEdgeSubtype v w).SameBranchPath
            ⟨a, hwa.symm⟩ ⟨b, hwb.symm⟩ :=
          fun h' ↦ hnsbp (sameBranchPath_of_contractVertex hu hv huv_ne huv_nadj hdeg h')
        let G' := G.contractEdgeSubtype v w
        have hn' :
            (Finset.univ.filter fun x : {t : U // t ≠ w} ↦ G'.degree x = 2).card < n := by
          let S' := Finset.univ.filter fun x : {t : U // t ≠ w} ↦ G'.degree x = 2
          let S := Finset.univ.filter fun x : U ↦ G.degree x = 2
          have hsub_s : insert w (S'.image Subtype.val) ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdw⟩
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
              have hy' := (Finset.mem_filter.mp hy).2
              rw [contractVertex_degree_eq hu hv huv_ne huv_nadj hdeg y] at hy'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩
          have hw_not : w ∉ S'.image Subtype.val := by
            intro h; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h; exact y.2 hy
          have hc := Finset.card_le_card hsub_s
          rw [Finset.card_insert_of_notMem hw_not,
            Finset.card_image_of_injective _ Subtype.val_injective] at hc
          change S.card = n at hn
          change S'.card < n
          omega
        have hih := ih _ hn' rfl hsub' (fun h' ↦ hab (congrArg Subtype.val h')) hnsbp'
        have heq_graph : (paAddEdge G a b).contractEdgeSubtype v w =
            paAddEdge G' ⟨a, hwa.symm⟩ ⟨b, hwb.symm⟩ := by
          ext x y
          rw [contractVertex_adj_iff,
            paAddEdge_adj_iff (fun h' ↦ hab (congrArg Subtype.val h')),
            contractVertex_adj_iff, paAddEdge_adj_iff hab, paAddEdge_adj_iff hab,
            paAddEdge_adj_iff hab]
          constructor
          · rintro ⟨hne, (hG | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩) |
              ⟨hxv, hG | ⟨hwa', _⟩ | ⟨hwb', _⟩⟩ |
              ⟨hyv, hG | ⟨_, hwb'⟩ | ⟨_, hwa'⟩⟩⟩
            · exact Or.inl ⟨hne, Or.inl hG⟩
            · exact Or.inr (Or.inl ⟨Subtype.ext hxa, Subtype.ext hyb⟩)
            · exact Or.inr (Or.inr ⟨Subtype.ext hxb, Subtype.ext hya⟩)
            · exact Or.inl ⟨hne, Or.inr (Or.inl ⟨hxv, hG⟩)⟩
            · exact (hwa hwa').elim
            · exact (hwb hwb').elim
            · exact Or.inl ⟨hne, Or.inr (Or.inr ⟨hyv, hG⟩)⟩
            · exact (hwb hwb').elim
            · exact (hwa hwa').elim
          · rintro (⟨hne, hG | ⟨hxv, hwy⟩ | ⟨hyv, hxw⟩⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩)
            · exact ⟨hne, Or.inl (Or.inl hG)⟩
            · exact ⟨hne, Or.inr (Or.inl ⟨hxv, Or.inl hwy⟩)⟩
            · exact ⟨hne, Or.inr (Or.inr ⟨hyv, Or.inl hxw⟩)⟩
            · exact ⟨fun h' ↦ hab (congrArg Subtype.val h'),
                Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
            · exact ⟨fun h' ↦ hab.symm (congrArg Subtype.val h'),
                Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        refine .subdiv ((paAddEdge_adj_iff hab).mpr (Or.inl hu))
          ((paAddEdge_adj_iff hab).mpr (Or.inl hv)) huv_ne ?_ ?_ (heq_graph ▸ hih)
        · rw [paAddEdge_adj_iff hab]
          rintro (h' | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact huv_nadj h'
          · exact hab_not_uv (Or.inl ⟨h1.symm, h2.symm⟩)
          · exact hab_not_uv (Or.inr ⟨h2.symm, h1.symm⟩)
        · intro x hx
          rw [paAddEdge_adj_iff hab] at hx
          rcases hx with h' | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hdeg x h'
          · exact (hwa h1).elim
          · exact (hwb h1).elim
      · have hno_other : ∀ w : U, w ≠ a → w ≠ b → ¬ G.HasDegTwo w :=
          fun w hwa hwb hd ↦ hex ⟨w, hasDegTwo_iff_degree_eq_two.mp hd, hwa, hwb⟩
        have hba_nadj : ¬ G.Adj a b := not_adj_of_not_sameBranchPath hnsbp
        by_cases ha2 : G.HasDegTwo a <;> by_cases hb2 : G.HasDegTwo b
        · obtain ⟨u₁, v₁, hu₁, hv₁, huv₁_ne, hdeg₁⟩ := ha2
          obtain ⟨u₂, v₂, hu₂, hv₂, huv₂_ne, hdeg₂⟩ := hb2
          have huv₁_nadj : ¬ G.Adj u₁ v₁ :=
            hsub.not_adj_of_deg_two hu₁ hv₁ huv₁_ne hdeg₁
          have huv₂_nadj : ¬ G.Adj u₂ v₂ :=
            hsub.not_adj_of_deg_two hu₂ hv₂ huv₂_ne hdeg₂
          have hsub1 : IsSubdivThreeConn (G.contractEdgeSubtype v₁ a) :=
            hsub.contractVertex_any hu₁ hv₁ huv₁_ne hdeg₁
          have hv₂a : v₂ ≠ a := fun h ↦ hba_nadj (h ▸ hv₂.symm)
          have hu₂a : u₂ ≠ a := fun h ↦ hba_nadj (h ▸ hu₂.symm)
          have hbu₂' : (G.contractEdgeSubtype v₁ a).Adj ⟨b, hab.symm⟩ ⟨u₂, hu₂a⟩ :=
            ⟨fun h' ↦ hu₂.ne (congrArg Subtype.val h'), Or.inl hu₂⟩
          have hbv₂' : (G.contractEdgeSubtype v₁ a).Adj ⟨b, hab.symm⟩ ⟨v₂, hv₂a⟩ :=
            ⟨fun h' ↦ hv₂.ne (congrArg Subtype.val h'), Or.inl hv₂⟩
          have huv₂'_ne : (⟨u₂, hu₂a⟩ : {t : U // t ≠ a}) ≠ ⟨v₂, hv₂a⟩ :=
            fun h' ↦ huv₂_ne (congrArg Subtype.val h')
          have hdeg₂' : ∀ x : {t : U // t ≠ a},
              (G.contractEdgeSubtype v₁ a).Adj ⟨b, hab.symm⟩ x →
              x = ⟨u₂, hu₂a⟩ ∨ x = ⟨v₂, hv₂a⟩ := by
            intro x hx
            rw [contractVertex_adj_iff] at hx
            rcases hx.2 with hG | ⟨hbv1, _⟩ | ⟨_, hba'⟩
            · rcases hdeg₂ x.1 hG with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
            · have hbv1' : b = v₁ := hbv1
              exact (hba_nadj (hbv1'.symm ▸ hv₁)).elim
            · exact (hba_nadj hba'.symm).elim
          have huv₂'_nadj :
              ¬ (G.contractEdgeSubtype v₁ a).Adj ⟨u₂, hu₂a⟩ ⟨v₂, hv₂a⟩ :=
            hsub1.not_adj_of_deg_two hbu₂' hbv₂' huv₂'_ne hdeg₂'
          have hpair_ne : s(u₁, v₁) ≠ s(u₂, v₂) := by
            intro hpeq
            rcases Sym2.eq_iff.mp hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huv₂'_nadj ⟨huv₂'_ne, Or.inr (Or.inr ⟨rfl, hu₁.symm⟩)⟩
            · exact huv₂'_nadj ⟨huv₂'_ne, Or.inr (Or.inl ⟨rfl, hu₁⟩)⟩
          have hsub2 : IsSubdivThreeConn
              ((G.contractEdgeSubtype v₁ a).contractEdgeSubtype ⟨v₂, hv₂a⟩ ⟨b, hab.symm⟩) :=
            hsub1.contractVertex_any hbu₂' hbv₂' huv₂'_ne hdeg₂'
          have h3'' :
              ((G.contractEdgeSubtype v₁ a).contractEdgeSubtype
                ⟨v₂, hv₂a⟩ ⟨b, hab.symm⟩).IsVertexConnected 3 := by
            apply hsub2.isVertexConnected_three_of_forall_not_hasDegTwo
            intro x hx
            rw [hasDegTwo_contractVertex_iff hbu₂' hbv₂' huv₂'_ne huv₂'_nadj hdeg₂' x,
              hasDegTwo_contractVertex_iff hu₁ hv₁ huv₁_ne huv₁_nadj hdeg₁ x.1] at hx
            exact hno_other x.1.1 x.1.2 (fun h' ↦ x.2 (Subtype.ext h')) hx
          exact .base (isVertexConnected_three_of_subdiv_two_addEdge hab
            hu₁ hv₁ huv₁_ne huv₁_nadj hdeg₁ hu₂ hv₂ huv₂_ne huv₂_nadj hdeg₂
            hba_nadj hpair_ne h3'')
        · -- Subcase 2b (a has deg 2, b does not)
          obtain ⟨u, v, hu, hv, huv_ne, hdeg⟩ := ha2
          have huv_nadj : ¬ G.Adj u v := hsub.not_adj_of_deg_two hu hv huv_ne hdeg
          have hsub' : IsSubdivThreeConn (G.contractEdgeSubtype v a) :=
            hsub.contractVertex_any hu hv huv_ne hdeg
          have h3' : (G.contractEdgeSubtype v a).IsVertexConnected 3 := by
            apply hsub'.isVertexConnected_three_of_forall_not_hasDegTwo
            intro x hx
            rw [hasDegTwo_contractVertex_iff hu hv huv_ne huv_nadj hdeg x] at hx
            by_cases hxb : x.1 = b
            · exact hb2 (hxb ▸ hx)
            · exact hno_other x.1 x.2 hxb hx
          exact .base (isVertexConnected_three_of_subdiv_one_addEdge hu hv huv_ne huv_nadj hdeg
            hab.symm (fun h' ↦ hba_nadj (h' ▸ hu)) (fun h' ↦ hba_nadj (h' ▸ hv)) h3')
        · -- Subcase 2b (b has deg 2, a does not)
          obtain ⟨u, v, hu, hv, huv_ne, hdeg⟩ := hb2
          have huv_nadj : ¬ G.Adj u v := hsub.not_adj_of_deg_two hu hv huv_ne hdeg
          have hsub' : IsSubdivThreeConn (G.contractEdgeSubtype v b) :=
            hsub.contractVertex_any hu hv huv_ne hdeg
          have h3' : (G.contractEdgeSubtype v b).IsVertexConnected 3 := by
            apply hsub'.isVertexConnected_three_of_forall_not_hasDegTwo
            intro x hx
            rw [hasDegTwo_contractVertex_iff hu hv huv_ne huv_nadj hdeg x] at hx
            by_cases hxa : x.1 = a
            · exact ha2 (hxa ▸ hx)
            · exact hno_other x.1 hxa x.2 hx
          have hswap : paAddEdge G a b = paAddEdge G b a := by
            ext x y; rw [paAddEdge_adj_iff hab, paAddEdge_adj_iff hab.symm]; tauto
          rw [hswap]
          exact .base (isVertexConnected_three_of_subdiv_one_addEdge hu hv huv_ne huv_nadj hdeg
            hab (fun h' ↦ hba_nadj (h' ▸ hu.symm)) (fun h' ↦ hba_nadj (h' ▸ hv.symm)) h3')
        · -- Subcase 2a: neither a nor b has degree 2, so G itself is 3-connected!
          have h3 : G.IsVertexConnected 3 := by
            apply hsub.isVertexConnected_three_of_forall_not_hasDegTwo
            intro x hx
            by_cases hxa : x = a
            · exact ha2 (hxa ▸ hx)
            · by_cases hxb : x = b
              · exact hb2 (hxb ▸ hx)
              · exact hno_other x hxa hxb hx
          refine .base ?_
          rw [isVertexConnected_iff] at h3 ⊢
          refine ⟨h3.1, fun s hs x y ↦ ?_⟩
          exact reachable_map_of_step (H := (G.paAddEdge a b).induce sᶜ) id
            (fun hadj ↦ Adj.reachable ((paAddEdge_adj_iff hab).mpr (Or.inl hadj)))
            (h3.2 hs x y)
  cases nonempty_fintype W
  exact hmain _ rfl h hab hnsbp

/-- Subdividing an existing edge `s(a, b)` of `H` on `W : Finset V` by inserting a new vertex
`w ∉ W` between `a` and `b`. -/
def subdivEdgeOneGraph [DecidableEq V] {W : Finset V} (H : SimpleGraph W) (a b : W)
    (w : V) (hw : w ∉ W) : SimpleGraph (insert w W : Finset V) where
  Adj x y :=
    (∃ (hx : x.1 ∈ W) (hy : y.1 ∈ W), H.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ ∧
      ¬ (x.1 = a.1 ∧ y.1 = b.1) ∧ ¬ (x.1 = b.1 ∧ y.1 = a.1)) ∨
    (x.1 = w ∧ (y.1 = a.1 ∨ y.1 = b.1)) ∨
    (y.1 = w ∧ (x.1 = a.1 ∨ x.1 = b.1))
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨hx, hy, hadj, h1, h2⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact Or.inl ⟨hy, hx, hadj.symm, fun hc ↦ h2 ⟨hc.2, hc.1⟩,
        fun hc ↦ h1 ⟨hc.2, hc.1⟩⟩
    · exact Or.inr (Or.inr ⟨hx, hy⟩)
    · exact Or.inr (Or.inl ⟨hy, hx⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hx, _, hadj, _, _⟩ | ⟨hx, ha | hb⟩ | ⟨hx, ha | hb⟩
    · exact H.loopless.irrefl ⟨x.1, hx⟩ hadj
    · exact hw (hx ▸ ha.symm ▸ a.2)
    · exact hw (hx ▸ hb.symm ▸ b.2)
    · exact hw (hx ▸ ha.symm ▸ a.2)
    · exact hw (hx ▸ hb.symm ▸ b.2)⟩

@[simp]
lemma subdivEdgeOneGraph_adj_iff [DecidableEq V] {W : Finset V} (H : SimpleGraph W) (a b : W)
    (w : V) (hw : w ∉ W) (x y : (insert w W : Finset V)) :
    (subdivEdgeOneGraph H a b w hw).Adj x y ↔
      (∃ (hx : x.1 ∈ W) (hy : y.1 ∈ W), H.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ ∧
        ¬ (x.1 = a.1 ∧ y.1 = b.1) ∧ ¬ (x.1 = b.1 ∧ y.1 = a.1)) ∨
      (x.1 = w ∧ (y.1 = a.1 ∨ y.1 = b.1)) ∨
      (y.1 = w ∧ (x.1 = a.1 ∨ x.1 = b.1)) := Iff.rfl

/-- Subdividing any existing edge of an `IsSubdivThreeConn` graph by a fresh vertex preserves
`IsSubdivThreeConn`. -/
theorem IsSubdivThreeConn.subdivEdgeOne [DecidableEq V] {W : Finset V} {H : SimpleGraph W}
    (h : IsSubdivThreeConn H) {a b : W} (hab : H.Adj a b) {w : V} (hw : w ∉ W) :
    IsSubdivThreeConn (subdivEdgeOneGraph H a b w hw) := by
  let H' := subdivEdgeOneGraph H a b w hw
  let w' : (insert w W : Finset V) := ⟨w, Finset.mem_insert_self w W⟩
  let a' : (insert w W : Finset V) := ⟨a.1, Finset.mem_insert_of_mem a.2⟩
  let b' : (insert w W : Finset V) := ⟨b.1, Finset.mem_insert_of_mem b.2⟩
  have hua : H'.Adj w' a' := Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hub : H'.Adj w' b' := Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
  have hab_ne : a' ≠ b' := fun h' ↦
    hab.ne (Subtype.ext (by rw [Subtype.ext_iff] at h'; exact h'))
  have hab_nadj : ¬ H'.Adj a' b' := by
    rintro (⟨_, _, _, h1, _⟩ | ⟨haw, _⟩ | ⟨hbw, _⟩)
    · exact h1 ⟨rfl, rfl⟩
    · exact hw (haw ▸ a.2)
    · exact hw (hbw ▸ b.2)
  have hdeg : ∀ x : (insert w W : Finset V), H'.Adj w' x → x = a' ∨ x = b' := by
    intro x hx
    rcases hx with ⟨hxw, _, _, _, _⟩ | ⟨_, hxa | hxb⟩ | ⟨_, hwa | hwb⟩
    · exact (hw hxw).elim
    · exact Or.inl (Subtype.ext hxa)
    · exact Or.inr (Subtype.ext hxb)
    · exact (hw ((show w = a.1 from hwa) ▸ a.2)).elim
    · exact (hw ((show w = b.1 from hwb) ▸ b.2)).elim
  let e : H ≃g H'.contractEdgeSubtype b' w' :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩,
            fun h' ↦ hw ((by rw [Subtype.ext_iff] at h'; exact h' : x.1 = w) ▸ x.2)⟩
          invFun := fun x ↦ ⟨x.1.1, by
            rcases Finset.mem_insert.mp x.1.2 with h1 | h1
            · exact (x.2 (Subtype.ext h1)).elim
            · exact h1⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
      map_rel_iff' := by
        intro x y
        rw [contractVertex_adj_iff]
        constructor
        · rintro ⟨hne, h1 | ⟨hxb, hwy⟩ | ⟨hyb, hxw⟩⟩
          · rcases h1 with ⟨hx, hy, hadj, _, _⟩ | ⟨hxw, _⟩ | ⟨hyw, _⟩
            · exact hadj
            · exact (hw (hxw ▸ x.2)).elim
            · exact (hw (hyw ▸ y.2)).elim
          · have hxb' : x.1 = b.1 := by rw [Subtype.ext_iff] at hxb; exact hxb
            rcases hdeg ⟨y.1, Finset.mem_insert_of_mem y.2⟩ hwy with hya | hyb
            · have hy' : y = a := Subtype.ext (by rw [Subtype.ext_iff] at hya; exact hya)
              exact (Subtype.ext hxb' : x = b).symm ▸ hy'.symm ▸ hab.symm
            · have hyb' : y.1 = b.1 := by rw [Subtype.ext_iff] at hyb; exact hyb
              exact (hne (Subtype.ext (Subtype.ext (hxb'.trans hyb'.symm)))).elim
          · have hyb' : y.1 = b.1 := by rw [Subtype.ext_iff] at hyb; exact hyb
            rcases hdeg ⟨x.1, Finset.mem_insert_of_mem x.2⟩ hxw.symm with hxa | hxb
            · have hx' : x = a := Subtype.ext (by rw [Subtype.ext_iff] at hxa; exact hxa)
              exact hx'.symm ▸ (Subtype.ext hyb' : y = b).symm ▸ hab
            · have hxb' : x.1 = b.1 := by rw [Subtype.ext_iff] at hxb; exact hxb
              exact (hne (Subtype.ext (Subtype.ext (hxb'.trans hyb'.symm)))).elim
        · intro hxy
          refine ⟨fun h' ↦ hxy.ne (Subtype.ext (congrArg (fun t ↦ t.1.1) h')), ?_⟩
          by_cases h1 : x = a ∧ y = b
          · rcases h1 with ⟨rfl, rfl⟩
            exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩)
          · by_cases h2 : x = b ∧ y = a
            · rcases h2 with ⟨rfl, rfl⟩
              exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩)
            · exact Or.inl (Or.inl ⟨x.2, y.2, hxy,
                fun hc ↦ h1 ⟨Subtype.ext hc.1, Subtype.ext hc.2⟩,
                fun hc ↦ h2 ⟨Subtype.ext hc.1, Subtype.ext hc.2⟩⟩) }
  exact .subdiv hua hub hab_ne hab_nadj hdeg (h.iso e)

/-- Attaching a fresh vertex `x ∉ W` adjacent to three vertices `u₀, u₁, u₂ : W`. -/
def addVertexThreeGraph [DecidableEq V] {W : Finset V} (H : SimpleGraph W)
    (u₀ u₁ u₂ : W) (x : V) (hx : x ∉ W) : SimpleGraph (insert x W : Finset V) where
  Adj p q :=
    (∃ (hp : p.1 ∈ W) (hq : q.1 ∈ W), H.Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩) ∨
    (p.1 = x ∧ (q.1 = u₀.1 ∨ q.1 = u₁.1 ∨ q.1 = u₂.1)) ∨
    (q.1 = x ∧ (p.1 = u₀.1 ∨ p.1 = u₁.1 ∨ p.1 = u₂.1))
  symm := ⟨fun p q h ↦ by
    rcases h with ⟨hp, hq, hadj⟩ | ⟨hp, hq⟩ | ⟨hq, hp⟩
    · exact Or.inl ⟨hq, hp, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨hp, hq⟩)
    · exact Or.inr (Or.inl ⟨hq, hp⟩)⟩
  loopless := ⟨fun p h ↦ by
    rcases h with ⟨hp, _, hadj⟩ | ⟨hp, h0 | h1 | h2⟩ | ⟨hp, h0 | h1 | h2⟩
    · exact H.loopless.irrefl ⟨p.1, hp⟩ hadj
    · exact hx (hp ▸ h0.symm ▸ u₀.2)
    · exact hx (hp ▸ h1.symm ▸ u₁.2)
    · exact hx (hp ▸ h2.symm ▸ u₂.2)
    · exact hx (hp ▸ h0.symm ▸ u₀.2)
    · exact hx (hp ▸ h1.symm ▸ u₁.2)
    · exact hx (hp ▸ h2.symm ▸ u₂.2)⟩

@[simp]
lemma addVertexThreeGraph_adj_iff [DecidableEq V] {W : Finset V} (H : SimpleGraph W)
    (u₀ u₁ u₂ : W) (x : V) (hx : x ∉ W) (p q : (insert x W : Finset V)) :
    (addVertexThreeGraph H u₀ u₁ u₂ x hx).Adj p q ↔
      (∃ (hp : p.1 ∈ W) (hq : q.1 ∈ W), H.Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩) ∨
      (p.1 = x ∧ (q.1 = u₀.1 ∨ q.1 = u₁.1 ∨ q.1 = u₂.1)) ∨
      (q.1 = x ∧ (p.1 = u₀.1 ∨ p.1 = u₁.1 ∨ p.1 = u₂.1)) := Iff.rfl

/-- Attaching a fresh vertex `x` adjacent to three pairwise distinct branch vertices (vertices not
of degree 2) of an `IsSubdivThreeConn` graph preserves `IsSubdivThreeConn`. -/
theorem IsSubdivThreeConn.addVertexThree [DecidableEq V] {W : Finset V} {H : SimpleGraph W}
    (h : IsSubdivThreeConn H) {u₀ u₁ u₂ : W}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hb₀ : ¬ H.HasDegTwo u₀) (hb₁ : ¬ H.HasDegTwo u₁) (hb₂ : ¬ H.HasDegTwo u₂)
    {x : V} (hx : x ∉ W) :
    IsSubdivThreeConn (addVertexThreeGraph H u₀ u₁ u₂ x hx) := by
  classical
  -- Prove abstractly on Option U, then transport by isomorphism Option W ≃g insert x W!
  let addOpt : ∀ {U : Type u} (G : SimpleGraph U) (a₀ a₁ a₂ : U), SimpleGraph (Option U) :=
    fun G a₀ a₁ a₂ ↦
      { Adj := fun p q ↦ match p, q with
          | some p', some q' => G.Adj p' q'
          | none, some q' => q' = a₀ ∨ q' = a₁ ∨ q' = a₂
          | some p', none => p' = a₀ ∨ p' = a₁ ∨ p' = a₂
          | none, none => False
        symm := ⟨fun p q h ↦ by cases p <;> cases q <;> first | exact h | exact h.symm⟩
        loopless := ⟨fun p h ↦ by
          cases p with
          | none => exact h
          | some p' => exact G.loopless.irrefl p' h⟩ }
  have hopt : ∀ {U : Type u} [hfin : Finite U] {G : SimpleGraph U}, IsSubdivThreeConn G →
      ∀ {a₀ a₁ a₂ : U}, a₀ ≠ a₁ → a₀ ≠ a₂ → a₁ ≠ a₂ →
      ¬ G.HasDegTwo a₀ → ¬ G.HasDegTwo a₁ → ¬ G.HasDegTwo a₂ →
      IsSubdivThreeConn (addOpt G a₀ a₁ a₂) := by
    intro U hfin G hG
    revert hfin
    induction hG with
    | @base U G h3 =>
      intro hfin a₀ a₁ a₂ h01 h02 h12 _ _ _
      refine .base ?_
      cases nonempty_fintype U
      rw [isVertexConnected_three_iff_card]
      refine ⟨?_, fun S hS ↦ ?_⟩
      · have h4 : 4 ≤ Nat.card U := h3.add_one_le_natCard (n := 3)
        rw [Nat.card_eq_fintype_card] at h4
        rw [Fintype.card_option]; omega
      · by_cases hnone : (none : Option U) ∈ S
        · let S' : Finset U := Finset.univ.filter fun y ↦ some y ∈ S
          have hS'_card : S'.card ≤ 1 := by
            have hsub : insert (none : Option U) (S'.image some) ⊆ S := by
              intro p hp
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact hnone
              · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp'
                exact (Finset.mem_filter.mp hy).2
            have hnot : (none : Option U) ∉ S'.image some := by
              intro hm; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hm; cases hy
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnot,
              Finset.card_image_of_injective _ (Option.some_injective U)] at hc
            omega
          have hconn' := ((isVertexConnected_three_iff_card G).mp h3).2 S' (by omega)
          let liftOpt : ((S' : Set U)ᶜ : Set U) → ((S : Set (Option U))ᶜ : Set (Option U)) :=
            fun r ↦ ⟨some r.1, fun hm ↦
              r.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
          have hne : Nonempty ((S : Set (Option U))ᶜ : Set (Option U)) := by
            obtain ⟨y⟩ := hconn'.nonempty
            exact ⟨liftOpt y⟩
          refine { preconnected := fun p q ↦ ?_, nonempty := hne }
          cases p with
          | mk pval hp =>
            cases pval with
            | none => exact (hp hnone).elim
            | some p' =>
              cases q with
              | mk qval hq =>
                cases qval with
                | none => exact (hq hnone).elim
                | some q' =>
                  exact reachable_map_of_step liftOpt (fun hadj ↦ Adj.reachable hadj)
                    (hconn' ⟨p', fun hm ↦ hp (Finset.mem_filter.mp hm).2⟩
                      ⟨q', fun hm ↦ hq (Finset.mem_filter.mp hm).2⟩)
        · let S' : Finset U := Finset.univ.filter fun y ↦ some y ∈ S
          have hS'_card : S'.card ≤ 2 := by
            have hsub : S'.image some ⊆ S := fun p hp ↦ by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
              exact (Finset.mem_filter.mp hy).2
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ (Option.some_injective U)] at hc
            omega
          have hconn' := ((isVertexConnected_three_iff_card G).mp h3).2 S' hS'_card
          let liftOpt : ((S' : Set U)ᶜ : Set U) → ((S : Set (Option U))ᶜ : Set (Option U)) :=
            fun r ↦ ⟨some r.1, fun hm ↦
              r.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
          have hlift : ∀ (y₁ y₂ : U) (h1 : some y₁ ∉ S) (h2 : some y₂ ∉ S),
              ((addOpt G a₀ a₁ a₂).induce (S : Set (Option U))ᶜ).Reachable
                ⟨some y₁, h1⟩ ⟨some y₂, h2⟩ := by
            intro y₁ y₂ h1 h2
            exact reachable_map_of_step liftOpt (fun hadj ↦ Adj.reachable hadj)
              (hconn' ⟨y₁, fun hm ↦ h1 (Finset.mem_filter.mp hm).2⟩
                ⟨y₂, fun hm ↦ h2 (Finset.mem_filter.mp hm).2⟩)
          have hex_nb : ∃ z : U,
              some z ∉ S ∧ (addOpt G a₀ a₁ a₂).Adj none (some z) := by
            have hsub : ¬ (({some a₀, some a₁, some a₂} : Finset (Option U)) ⊆ S) := by
              intro h'; have hc := Finset.card_le_card h'
              have hcard3 : ({some a₀, some a₁, some a₂} : Finset (Option U)).card = 3 := by
                rw [Finset.card_insert_of_notMem,
                  Finset.card_pair ((Option.some_injective U).ne h12)]
                simp [h01, h02]
              omega
            obtain ⟨p, hp3, hpS⟩ := Finset.not_subset.mp hsub
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp3
            rcases hp3 with h0 | h1 | h2
            · exact ⟨a₀, h0 ▸ hpS, Or.inl rfl⟩
            · exact ⟨a₁, h1 ▸ hpS, Or.inr (Or.inl rfl)⟩
            · exact ⟨a₂, h2 ▸ hpS, Or.inr (Or.inr rfl)⟩
          obtain ⟨z, hzS, hnz⟩ := hex_nb
          have hreach_none : ((addOpt G a₀ a₁ a₂).induce (S : Set (Option U))ᶜ).Reachable
              ⟨none, hnone⟩ ⟨some z, hzS⟩ :=
            Adj.reachable (G := (addOpt G a₀ a₁ a₂).induce (S : Set (Option U))ᶜ)
              (u := ⟨none, hnone⟩) (v := ⟨some z, hzS⟩) hnz
          have hto_z : ∀ p : ((S : Set (Option U))ᶜ : Set (Option U)),
              ((addOpt G a₀ a₁ a₂).induce (S : Set (Option U))ᶜ).Reachable
                p ⟨some z, hzS⟩ := by
            rintro ⟨p, hp⟩
            cases p with
            | none => exact hreach_none
            | some y => exact hlift y z hp hzS
          refine { preconnected := fun p q ↦ ?_, nonempty := ⟨⟨none, hnone⟩⟩ }
          exact (hto_z p).trans (hto_z q).symm
    | @subdiv U G w u v hu hv huv_ne huv_nadj hdeg hprev ih =>
      intro hfin a₀ a₁ a₂ h01 h02 h12 hb₀ hb₁ hb₂
      have hw2 : G.HasDegTwo w := ⟨u, v, hu, hv, huv_ne, hdeg⟩
      have ha0w : a₀ ≠ w := fun h' ↦ hb₀ (h' ▸ hw2)
      have ha1w : a₁ ≠ w := fun h' ↦ hb₁ (h' ▸ hw2)
      have ha2w : a₂ ≠ w := fun h' ↦ hb₂ (h' ▸ hw2)
      let a₀' : {t : U // t ≠ w} := ⟨a₀, ha0w⟩
      let a₁' : {t : U // t ≠ w} := ⟨a₁, ha1w⟩
      let a₂' : {t : U // t ≠ w} := ⟨a₂, ha2w⟩
      have hih := ih (fun h' ↦ h01 (congrArg Subtype.val h'))
        (fun h' ↦ h02 (congrArg Subtype.val h')) (fun h' ↦ h12 (congrArg Subtype.val h'))
        (fun h' ↦ hb₀ ((hasDegTwo_contractVertex_iff hu hv huv_ne huv_nadj hdeg a₀').mp h'))
        (fun h' ↦ hb₁ ((hasDegTwo_contractVertex_iff hu hv huv_ne huv_nadj hdeg a₁').mp h'))
        (fun h' ↦ hb₂ ((hasDegTwo_contractVertex_iff hu hv huv_ne huv_nadj hdeg a₂').mp h'))
      let e : addOpt (G.contractEdgeSubtype v w) a₀' a₁' a₂' ≃g
          (addOpt G a₀ a₁ a₂).contractEdgeSubtype (some v) (some w) :=
        { toEquiv :=
            { toFun := fun p ↦ match p with
                | none => ⟨none, by simp⟩
                | some x => ⟨some x.1, fun h' ↦ x.2 (Option.some.inj h')⟩
              invFun := fun p ↦ match p with
                | ⟨none, _⟩ => none
                | ⟨some x, hx⟩ => some ⟨x, fun h' ↦ hx (congrArg some h')⟩
              left_inv := fun p ↦ by cases p <;> rfl
              right_inv := fun p ↦ by rcases p with ⟨none | x, hx⟩ <;> rfl }
          map_rel_iff' := by
            intro p q
            cases p with
            | none =>
              cases q with
              | none =>
                change ((addOpt G a₀ a₁ a₂).contractEdgeSubtype
                  (some v) (some w)).Adj _ _ ↔ False
                rw [contractVertex_adj_iff]
                simp
              | some y =>
                change ((addOpt G a₀ a₁ a₂).contractEdgeSubtype (some v) (some w)).Adj _ _ ↔
                  y = a₀' ∨ y = a₁' ∨ y = a₂'
                rw [contractVertex_adj_iff]
                constructor
                · rintro ⟨_, h1 | ⟨h2, _⟩ | ⟨_, h3⟩⟩
                  · rcases h1 with h | h | h
                    · exact Or.inl (Subtype.ext h)
                    · exact Or.inr (Or.inl (Subtype.ext h))
                    · exact Or.inr (Or.inr (Subtype.ext h))
                  · cases h2
                  · rcases h3 with h | h | h
                    · exact (ha0w h.symm).elim
                    · exact (ha1w h.symm).elim
                    · exact (ha2w h.symm).elim
                · rintro (rfl | rfl | rfl)
                  · exact ⟨(by intro h'; cases congrArg Subtype.val h'), Or.inl (Or.inl rfl)⟩
                  · exact ⟨(by intro h'; cases congrArg Subtype.val h'),
                      Or.inl (Or.inr (Or.inl rfl))⟩
                  · exact ⟨(by intro h'; cases congrArg Subtype.val h'),
                      Or.inl (Or.inr (Or.inr rfl))⟩
            | some x =>
              cases q with
              | none =>
                change ((addOpt G a₀ a₁ a₂).contractEdgeSubtype (some v) (some w)).Adj _ _ ↔
                  x = a₀' ∨ x = a₁' ∨ x = a₂'
                rw [contractVertex_adj_iff]
                constructor
                · rintro ⟨_, h1 | ⟨_, h2⟩ | ⟨h3, _⟩⟩
                  · rcases h1 with h | h | h
                    · exact Or.inl (Subtype.ext h)
                    · exact Or.inr (Or.inl (Subtype.ext h))
                    · exact Or.inr (Or.inr (Subtype.ext h))
                  · rcases h2 with h | h | h
                    · exact (ha0w h.symm).elim
                    · exact (ha1w h.symm).elim
                    · exact (ha2w h.symm).elim
                  · cases h3
                · rintro (rfl | rfl | rfl)
                  · exact ⟨(by intro h'; cases congrArg Subtype.val h'), Or.inl (Or.inl rfl)⟩
                  · exact ⟨(by intro h'; cases congrArg Subtype.val h'),
                      Or.inl (Or.inr (Or.inl rfl))⟩
                  · exact ⟨(by intro h'; cases congrArg Subtype.val h'),
                      Or.inl (Or.inr (Or.inr rfl))⟩
              | some y =>
                change ((addOpt G a₀ a₁ a₂).contractEdgeSubtype (some v) (some w)).Adj _ _ ↔
                  (G.contractEdgeSubtype v w).Adj x y
                rw [contractVertex_adj_iff, contractVertex_adj_iff]
                constructor
                · rintro ⟨hne, h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
                  · exact ⟨fun h' ↦ hne (Subtype.ext
                        (congrArg (fun t : {s // s ≠ w} ↦ some t.1) h')), Or.inl h1⟩
                  · exact ⟨fun h' ↦ hne (Subtype.ext
                        (congrArg (fun t : {s // s ≠ w} ↦ some t.1) h')),
                      Or.inr (Or.inl ⟨Option.some.inj h2, h3⟩)⟩
                  · exact ⟨fun h' ↦ hne (Subtype.ext
                        (congrArg (fun t : {s // s ≠ w} ↦ some t.1) h')),
                      Or.inr (Or.inr ⟨Option.some.inj h2, h3⟩)⟩
                · rintro ⟨hne, h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
                  · exact ⟨fun h' ↦ hne (Subtype.ext
                        (Option.some.inj (congrArg Subtype.val h'))), Or.inl h1⟩
                  · exact ⟨fun h' ↦ hne (Subtype.ext
                        (Option.some.inj (congrArg Subtype.val h'))),
                      Or.inr (Or.inl ⟨congrArg some h2, h3⟩)⟩
                  · exact ⟨fun h' ↦ hne (Subtype.ext
                        (Option.some.inj (congrArg Subtype.val h'))),
                      Or.inr (Or.inr ⟨congrArg some h2, h3⟩)⟩ }
      refine .subdiv (u := some u) (v := some v) hu hv ((Option.some_injective _).ne huv_ne)
        huv_nadj (fun p hp ↦ ?_) (hih.iso e)
      cases p with
      | none =>
        rcases hp with h | h | h
        · exact (ha0w h.symm).elim
        · exact (ha1w h.symm).elim
        · exact (ha2w h.symm).elim
      | some y =>
        rcases hdeg y hp with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
  let eFin : addOpt H u₀ u₁ u₂ ≃g addVertexThreeGraph H u₀ u₁ u₂ x hx :=
    { toEquiv :=
        { toFun := fun p ↦ match p with
            | none => ⟨x, Finset.mem_insert_self x W⟩
            | some y => ⟨y.1, Finset.mem_insert_of_mem y.2⟩
          invFun := fun p ↦ if hp : p.1 ∈ W then some ⟨p.1, hp⟩ else none
          left_inv := fun p ↦ by
            cases p with
            | none => simp [hx]
            | some y => simp [y.2]
          right_inv := fun p ↦ by
            by_cases hp : p.1 ∈ W
            · simp [hp]
            · have hpx : p.1 = x := (Finset.mem_insert.mp p.2).resolve_right hp
              simp only [hp, dite_false]
              exact Subtype.ext hpx.symm }
      map_rel_iff' := by
        intro p q
        cases p with
        | none =>
          cases q with
          | none =>
            change (addVertexThreeGraph H u₀ u₁ u₂ x hx).Adj ⟨x, _⟩ ⟨x, _⟩ ↔ False
            simp only [addVertexThreeGraph_adj_iff, iff_false]
            rintro (⟨hxW, _, _⟩ | ⟨_, h0 | h1 | h2⟩ | ⟨_, h0 | h1 | h2⟩)
            · exact hx hxW
            · exact hx (h0 ▸ u₀.2)
            · exact hx (h1 ▸ u₁.2)
            · exact hx (h2 ▸ u₂.2)
            · exact hx (h0 ▸ u₀.2)
            · exact hx (h1 ▸ u₁.2)
            · exact hx (h2 ▸ u₂.2)
          | some z =>
            change (addVertexThreeGraph H u₀ u₁ u₂ x hx).Adj ⟨x, _⟩ ⟨z.1, _⟩ ↔
              z = u₀ ∨ z = u₁ ∨ z = u₂
            rw [addVertexThreeGraph_adj_iff]
            constructor
            · rintro (⟨hxW, _, _⟩ | ⟨_, h0 | h1 | h2⟩ | ⟨hzx, _⟩)
              · exact (hx hxW).elim
              · exact Or.inl (Subtype.ext h0)
              · exact Or.inr (Or.inl (Subtype.ext h1))
              · exact Or.inr (Or.inr (Subtype.ext h2))
              · exact (hx (hzx ▸ z.2)).elim
            · rintro (rfl | rfl | rfl)
              · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
              · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
              · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
        | some y =>
          cases q with
          | none =>
            change (addVertexThreeGraph H u₀ u₁ u₂ x hx).Adj ⟨y.1, _⟩ ⟨x, _⟩ ↔
              y = u₀ ∨ y = u₁ ∨ y = u₂
            rw [addVertexThreeGraph_adj_iff]
            constructor
            · rintro (⟨_, hxW, _⟩ | ⟨hyx, _⟩ | ⟨_, h0 | h1 | h2⟩)
              · exact (hx hxW).elim
              · exact (hx (hyx ▸ y.2)).elim
              · exact Or.inl (Subtype.ext h0)
              · exact Or.inr (Or.inl (Subtype.ext h1))
              · exact Or.inr (Or.inr (Subtype.ext h2))
            · rintro (rfl | rfl | rfl)
              · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)
              · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩)
          | some z =>
            change (addVertexThreeGraph H u₀ u₁ u₂ x hx).Adj
              ⟨y.1, _⟩ ⟨z.1, _⟩ ↔ H.Adj y z
            rw [addVertexThreeGraph_adj_iff]
            constructor
            · rintro (⟨_, _, hadj⟩ | ⟨hyx, _⟩ | ⟨hzx, _⟩)
              · exact hadj
              · exact (hx (hyx ▸ y.2)).elim
              · exact (hx (hzx ▸ z.2)).elim
            · intro hyz
              exact Or.inl ⟨y.2, z.2, hyz⟩ }
  exact (hopt h h01 h02 h12 hb₀ hb₁ hb₂).iso eFin

end SubdivOperations

end SimpleGraph
