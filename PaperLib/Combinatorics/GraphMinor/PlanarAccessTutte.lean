/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessExpand

/-!
# Tutte Contractible Edges, K4 Base Map, and Cyclic Arc Splits

This module supplies the combinatorial ingredients for Thomassen's inductive proof of Whitney's
spherical embedding theorem:

1. **Tutte's Contractible Edge Theorem** (`exists_contractible_edge_of_threeConnected`): every
   finite $3$-connected graph on at least $5$ vertices has an edge whose contraction remains
   $3$-connected.
2. **Base Case $K_4$** (`completeGraphFin4Map`, `exists_spherical_rotationMap_of_card_four`):
   explicit spherical rotation map on $K_4$, verified without `native_decide`.
3. **Cyclic Arc Split Lemma** (`cyclicDist`, `exists_cyclic_arc_split`): on `Fin k` ($k \ge 2$),
   two covering predicates without $3$ common points and without an alternating $4$-tuple admit
   a clean partition into two complementary cyclic arcs.
-/

@[expose] public section

namespace SimpleGraph

open TauCeti

universe u

/-! ### Section 1: Tutte's Contractible Edge Theorem -/

section TutteContractible

variable {V : Type u}

private lemma walk_exists_adj_mem_notMem_sup {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, u ∈ p.support ∧ v ∈ p.support ∧ G.Adj u v := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ S
    · obtain ⟨u, hu, v, hv, hus, hvs, hadj⟩ := ih hy hb
      exact ⟨u, hu, v, hv, List.mem_cons_of_mem _ hus, List.mem_cons_of_mem _ hvs, hadj⟩
    · exact ⟨x, ha, y, hy, List.mem_cons_self,
        List.mem_cons_of_mem _ q.start_mem_support, hxy⟩

private lemma exists_component_of_not_connected {G : SimpleGraph V} {T : Set V}
    (hne : Tᶜ.Nonempty) (hnc : ¬ (G.induce Tᶜ).Connected) :
    ∃ C : Set V, C ⊆ Tᶜ ∧ C.Nonempty ∧ (Tᶜ \ C).Nonempty ∧ (G.induce C).Connected ∧
      ∀ a ∈ C, ∀ b ∈ Tᶜ \ C, ¬ G.Adj a b := by
  classical
  have hpre : ¬ (G.induce Tᶜ).Preconnected := by
    intro hp
    obtain ⟨x, hx⟩ := hne
    exact hnc { preconnected := hp, nonempty := ⟨⟨x, hx⟩⟩ }
  rw [SimpleGraph.Preconnected] at hpre
  push Not at hpre
  obtain ⟨a, b, hab⟩ := hpre
  let C : Set V := {v | ∃ hv : v ∈ Tᶜ, (G.induce Tᶜ).Reachable a ⟨v, hv⟩}
  have hCsub : C ⊆ Tᶜ := fun _ ⟨hv, _⟩ ↦ hv
  have haC : a.1 ∈ C := ⟨a.2, Reachable.refl a⟩
  have hbD : b.1 ∈ Tᶜ \ C := ⟨b.2, fun ⟨_, hr⟩ ↦ hab hr⟩
  have hconnC : (G.induce C).Connected := by
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨a.1, haC⟩⟩ }
    have hto : ∀ w : C, (G.induce C).Reachable ⟨a.1, haC⟩ w := by
      intro w
      obtain ⟨hwT, ⟨p⟩⟩ := w.2
      have hsup : ∀ x ∈ p.support, x.1 ∈ C := by
        intro x hx
        exact ⟨x.2, ⟨p.takeUntil x hx⟩⟩
      have hwalk : ∀ {s t : ↥(Tᶜ)} (q : (G.induce Tᶜ).Walk s t)
          (hs : ∀ x ∈ q.support, x.1 ∈ C),
          (G.induce C).Reachable ⟨s.1, hs s q.start_mem_support⟩
            ⟨t.1, hs t q.end_mem_support⟩ := by
        intro s t q
        induction q with
        | nil => intro _; exact Reachable.refl _
        | @cons x y z hxy r ih =>
          intro hs
          have hr := ih (fun u hu ↦ hs u (List.mem_cons_of_mem _ hu))
          exact (Adj.reachable (G := G.induce C)
            (u := ⟨x.1, hs x List.mem_cons_self⟩)
            (v := ⟨y.1, hs y (List.mem_cons_of_mem _ r.start_mem_support)⟩) hxy).trans hr
      exact hwalk p hsup
    exact (hto u).symm.trans (hto v)
  refine ⟨C, hCsub, ⟨a.1, haC⟩, ⟨b.1, hbD⟩, hconnC, fun x hx y hy hadj ↦ ?_⟩
  obtain ⟨hxT, hax⟩ := hx
  exact hy.2 ⟨hy.1, hax.trans
    (Adj.reachable (G := G.induce Tᶜ) (u := ⟨x, hxT⟩) (v := ⟨y, hy.1⟩) hadj)⟩

private lemma exists_third_sep_of_not_threeConnected_contractVertex [Fintype V]
    {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V)
    {x y : V} (hxy : G.Adj x y) (hnc : ¬ (contractEdgeSubtype G x y).IsVertexConnected 3) :
    ∃ w : V, w ≠ x ∧ w ≠ y ∧ ¬ (G.induce ({x, y, w} : Set V)ᶜ).Connected := by
  classical
  have hcard' : 4 ≤ Fintype.card {v : V // v ≠ y} := by
    have h1 := natCard_subtype_ne_add_one (V := V) y
    simp only [Nat.card_eq_fintype_card] at h1
    omega
  rw [isVertexConnected_three_iff_card] at hnc
  push Not at hnc
  obtain ⟨S, hScard, hSnc⟩ := hnc hcard'
  let z : {v : V // v ≠ y} := ⟨x, hxy.ne⟩
  have hzS : z ∈ S := by
    by_contra hznot
    let SV : Finset V := S.map (Function.Embedding.subtype _)
    have hSVcard : SV.card ≤ 2 := by simpa [SV] using hScard
    have hconnSV : (G.induce (SV : Set V)ᶜ).Connected :=
      ((isVertexConnected_three_iff_card G).mp h3).2 SV hSVcard
    have hmem_S : ∀ v : V, v ∈ SV ↔ ∃ h : v ≠ y, ⟨v, h⟩ ∈ S := by
      intro v; simp [SV]
    let φ : ((SV : Set V)ᶜ : Set V) →
        ((S : Set {v : V // v ≠ y})ᶜ : Set {v : V // v ≠ y}) :=
      fun v ↦
        if h : v.1 = y then ⟨z, hznot⟩
        else ⟨⟨v.1, h⟩, fun hm ↦ v.2 ((hmem_S v.1).mpr ⟨h, hm⟩)⟩
    have hφ_surj : Function.Surjective φ := by
      intro w
      have hwSV : w.1.1 ∉ SV := by
        intro hm
        obtain ⟨h', hs⟩ := (hmem_S w.1.1).mp hm
        exact w.2 hs
      refine ⟨⟨w.1.1, hwSV⟩, ?_⟩
      simp only [φ, w.1.2, ↓reduceDIte]
    have hφ_step : ∀ u v : ((SV : Set V)ᶜ : Set V), G.Adj u.1 v.1 →
        φ u = φ v ∨ ((contractEdgeSubtype G x y).induce (S : Set _)ᶜ).Adj (φ u) (φ v) := by
      intro u v huv
      by_cases hu : u.1 = y
      · by_cases hv : v.1 = y
        · exact (G.ne_of_adj huv (hu.trans hv.symm)).elim
        · simp only [φ, hu, hv, ↓reduceDIte]
          by_cases hvx : v.1 = x
          · left; apply Subtype.ext; exact Subtype.ext hvx.symm
          · right
            refine ⟨fun h ↦ hvx (congrArg Subtype.val h).symm,
              Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
            simpa [hu] using huv
      · by_cases hv : v.1 = y
        · simp only [φ, hu, hv, ↓reduceDIte]
          by_cases hux : u.1 = x
          · left; apply Subtype.ext; exact Subtype.ext hux
          · right
            refine ⟨fun h ↦ hux (congrArg Subtype.val h),
              Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
            simpa [hv] using huv
        · simp only [φ, hu, hv, ↓reduceDIte]
          right
          exact ⟨fun h ↦ G.ne_of_adj huv (congrArg (fun t : {t : V // t ≠ y} ↦ t.1) h),
            Or.inl huv⟩
    have hφ_reach : ∀ a b : ((SV : Set V)ᶜ : Set V),
        ((contractEdgeSubtype G x y).induce (S : Set _)ᶜ).Reachable (φ a) (φ b) := by
      intro a b
      obtain ⟨p⟩ := hconnSV a b
      induction p with
      | nil => exact Reachable.refl _
      | cons hadj _ ih =>
        rcases hφ_step _ _ hadj with heq | hadj'
        · rwa [heq]
        · exact (Adj.reachable hadj').trans ih
    apply hSnc
    obtain ⟨v₀⟩ := hconnSV.nonempty
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨φ v₀⟩ }
    obtain ⟨a', rfl⟩ := hφ_surj a
    obtain ⟨b', rfl⟩ := hφ_surj b
    exact hφ_reach a' b'
  -- S must contain another element w' ≠ z (otherwise S = {z}, leaving G - {x, y} connected)
  have hex_w : ∃ w' ∈ S, w' ≠ z := by
    by_contra hall
    push Not at hall
    have hSeq : (S : Set {v : V // v ≠ y}) = {z} := by
      ext v
      simp only [Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨hall v, fun h ↦ h ▸ hzS⟩
    have hconnXY : (G.induce ({x, y} : Set V)ᶜ).Connected :=
      connected_induce_compl_pair_of_threeConnected h3 x y
    let e : (contractEdgeSubtype G x y).induce (S : Set _)ᶜ ≃g G.induce ({x, y} : Set V)ᶜ :=
      { toFun := fun v ↦ ⟨v.1.1, by
          rintro (hx | hy)
          · have hvz : v.1 = z := Subtype.ext hx
            exact v.2 (Finset.mem_coe.mpr (hvz ▸ hzS))
          · exact v.1.2 hy⟩
        invFun := fun v ↦ ⟨⟨v.1, fun h ↦ v.2 (Or.inr h)⟩, by
          rw [hSeq]; intro h; exact v.2 (Or.inl (congrArg Subtype.val h))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro a b
          have hax : a.1.1 ≠ x := fun h ↦
            a.2 (Finset.mem_coe.mpr ((Subtype.ext h : a.1 = z) ▸ hzS))
          have hbx : b.1.1 ≠ x := fun h ↦
            b.2 (Finset.mem_coe.mpr ((Subtype.ext h : b.1 = z) ▸ hzS))
          change G.Adj a.1.1 b.1.1 ↔ (contractEdgeSubtype G x y).Adj a.1 b.1
          constructor
          · intro h; exact ⟨fun he ↦ G.ne_of_adj h (congrArg Subtype.val he), Or.inl h⟩
          · rintro ⟨_, h | ⟨ha, _⟩ | ⟨hb, _⟩⟩
            · exact h
            · exact (hax ha).elim
            · exact (hbx hb).elim }
    exact hSnc (e.connected_iff.mpr hconnXY)
  obtain ⟨w', hw'S, hw'ne⟩ := hex_w
  have hSeq : (S : Set {v : V // v ≠ y}) = {z, w'} := by
    have hsub : ({z, w'} : Finset _) ⊆ S := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    have hcard_eq : ({z, w'} : Finset _).card = S.card := by
      have h2 : ({z, w'} : Finset _).card = 2 := Finset.card_pair hw'ne.symm
      have hle := Finset.card_le_card hsub
      omega
    have hfeq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    rw [← hfeq]
    ext v; simp
  refine ⟨w'.1, fun h ↦ hw'ne (Subtype.ext h), w'.2, fun hconnW ↦ hSnc ?_⟩
  let e : (contractEdgeSubtype G x y).induce (S : Set _)ᶜ ≃g G.induce ({x, y, w'.1} : Set V)ᶜ :=
    { toFun := fun v ↦ ⟨v.1.1, by
        rintro (hx | hy | hw)
        · exact v.2 (Finset.mem_coe.mpr ((Subtype.ext hx : v.1 = z) ▸ hzS))
        · exact v.1.2 hy
        · exact v.2 (Finset.mem_coe.mpr ((Subtype.ext hw : v.1 = w') ▸ hw'S))⟩
      invFun := fun v ↦ ⟨⟨v.1, fun h ↦ v.2 (Or.inr (Or.inl h))⟩, by
        rw [hSeq]
        rintro (h | h)
        · exact v.2 (Or.inl (congrArg Subtype.val h))
        · exact v.2 (Or.inr (Or.inr (congrArg Subtype.val h)))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        have hax : a.1.1 ≠ x := fun h ↦
          a.2 (Finset.mem_coe.mpr ((Subtype.ext h : a.1 = z) ▸ hzS))
        have hbx : b.1.1 ≠ x := fun h ↦
          b.2 (Finset.mem_coe.mpr ((Subtype.ext h : b.1 = z) ▸ hzS))
        change G.Adj a.1.1 b.1.1 ↔ (contractEdgeSubtype G x y).Adj a.1 b.1
        constructor
        · intro h; exact ⟨fun he ↦ G.ne_of_adj h (congrArg Subtype.val he), Or.inl h⟩
        · rintro ⟨_, h | ⟨ha, _⟩ | ⟨hb, _⟩⟩
          · exact h
          · exact (hax ha).elim
          · exact (hbx hb).elim }
  exact e.connected_iff.mpr hconnW

/-- **Tutte's Contractible Edge Theorem.** Every finite $3$-vertex-connected simple graph on at
least $5$ vertices has an edge whose contraction produces a $3$-vertex-connected graph. -/
theorem exists_contractible_edge_of_threeConnected [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Nat.card V) :
    ∃ x y : V, G.Adj x y ∧ (contractEdgeSubtype G x y).IsVertexConnected 3 := by
  cases nonempty_fintype V
  classical
  have h5' : 5 ≤ Fintype.card V := by rwa [Nat.card_eq_fintype_card] at h5
  by_contra hno
  push Not at hno
  -- A valid separation witness (x, y, w, C)
  let Good (x y w : V) (C : Set V) : Prop :=
    G.Adj x y ∧ w ≠ x ∧ w ≠ y ∧ C ⊆ ({x, y, w} : Set V)ᶜ ∧ C.Nonempty ∧
      (({x, y, w} : Set V)ᶜ \ C).Nonempty ∧ (G.induce C).Connected ∧
      ∀ a ∈ C, ∀ b ∈ ({x, y, w} : Set V)ᶜ \ C, ¬ G.Adj a b
  have hex_good_of_adj : ∀ {x y : V}, G.Adj x y → ∃ w C, Good x y w C := by
    intro x y hxy
    obtain ⟨w, hwx, hwy, hnc⟩ :=
      exists_third_sep_of_not_threeConnected_contractVertex h3 h5' hxy (hno x y hxy)
    have hneT : (({x, y, w} : Set V)ᶜ).Nonempty := by
      have hcardT : ({x, y, w} : Finset V).card ≤ 3 := by
        have h1 := Finset.card_insert_le x ({y, w} : Finset V)
        have h2 := Finset.card_insert_le y ({w} : Finset V)
        have h3w : ({w} : Finset V).card = 1 := Finset.card_singleton w
        omega
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {x, y, w}) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
      exact ⟨v, by simpa using hv⟩
    obtain ⟨C, hsub, hCne, hDne, hCconn, hnoedge⟩ := exists_component_of_not_connected hneT hnc
    exact ⟨w, C, hxy, hwx, hwy, hsub, hCne, hDne, hCconn, hnoedge⟩
  -- Pick some edge of G (exists since every vertex has degree ≥ 3)
  have hex_k : ∃ k : ℕ, ∃ x y w C, Good x y w C ∧ C.ncard = k := by
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hdeg := h3.three_le_degree_of_three v₀
    obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v₀).card by
      rw [card_neighborFinset_eq_degree]; omega)
    obtain ⟨w, C, hgood⟩ := hex_good_of_adj ((mem_neighborFinset G v₀ v₁).mp hv₁)
    exact ⟨C.ncard, v₀, v₁, w, C, hgood, rfl⟩
  let k₀ := Nat.find hex_k
  obtain ⟨x, y, w, C, ⟨hxy, hwx, hwy, hCsub, hCne, hDne, _, hnoCD⟩, hCcard⟩ :=
    Nat.find_spec hex_k
  have hmin : ∀ x' y' w' C', Good x' y' w' C' → k₀ ≤ C'.ncard :=
    fun x' y' w' C' hg ↦ Nat.find_min' hex_k ⟨x', y', w', C', hg, rfl⟩
  -- Step A: w has a neighbor u ∈ C (since G - {x, y} is connected)
  obtain ⟨c₀, hc₀⟩ := hCne
  have hconnXY : (G.induce ({x, y} : Set V)ᶜ).Connected :=
    connected_induce_compl_pair_of_threeConnected h3 x y
  have hc₀XY : c₀ ∈ ({x, y} : Set V)ᶜ := by
    have hc := hCsub hc₀
    rintro (rfl | rfl)
    · exact hc (Or.inl rfl)
    · exact hc (Or.inr (Or.inl rfl))
  have hwXY : w ∈ ({x, y} : Set V)ᶜ := by
    rintro (rfl | rfl)
    · exact hwx rfl
    · exact hwy rfl
  obtain ⟨p_cw⟩ := hconnXY ⟨c₀, hc₀XY⟩ ⟨w, hwXY⟩
  have hstep_wu : ∃ u ∈ C, G.Adj w u := by
    let SC : Set (({x, y} : Set V)ᶜ : Set V) := {v | v.1 ∈ C}
    have hnotw : (⟨w, hwXY⟩ : ↥(({x, y} : Set V)ᶜ)) ∉ SC := fun hwC ↦
      hCsub hwC (Or.inr (Or.inr rfl))
    obtain ⟨u', hu', v', hv', _, _, hadj⟩ :=
      walk_exists_adj_mem_notMem_sup (S := SC) p_cw hc₀ hnotw
    have hv_eq_w : v'.1 = w := by
      by_contra hvw
      have hvD : v'.1 ∈ ({x, y, w} : Set V)ᶜ \ C := by
        refine ⟨?_, hv'⟩
        rintro (h1 | h2 | h3)
        · exact v'.2 (Or.inl h1)
        · exact v'.2 (Or.inr h2)
        · exact hvw h3
      exact hnoCD u'.1 hu' v'.1 hvD hadj
    exact ⟨u'.1, hu', hv_eq_w ▸ hadj.symm⟩
  obtain ⟨u, huC, hwu⟩ := hstep_wu
  -- Step B: apply separation to edge (w, u)
  obtain ⟨z, A, _, hzw, hzu, hAsub, hAne, hBne, hAconn, hnoAB⟩ := hex_good_of_adj hwu
  let T' : Set V := {w, u, z}
  let B : Set V := T'ᶜ \ A
  -- Since G.Adj x y, {x, y} cannot meet both A and B; extract component K disjoint from {x, y}
  have hex_K : ∃ K : Set V, K ⊆ T'ᶜ ∧ K.Nonempty ∧ (G.induce K).Connected ∧
      (∀ a ∈ K, ∀ b ∈ T'ᶜ \ K, ¬ G.Adj a b) ∧ x ∉ K ∧ y ∉ K := by
    by_cases hxyA : x ∉ A ∧ y ∉ A
    · exact ⟨A, hAsub, hAne, hAconn, hnoAB, hxyA.1, hxyA.2⟩
    · have hxyB : x ∉ B ∧ y ∉ B := by
        have hdisj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := hnoAB
        rcases not_and_or.mp hxyA with hxA | hyA
        · push Not at hxA
          refine ⟨fun hxB ↦ hxB.2 hxA, fun hyB ↦ hdisj x hxA y hyB hxy⟩
        · push Not at hyA
          refine ⟨fun hxB ↦ hdisj y hyA x hxB hxy.symm, fun hyB ↦ hyB.2 hyA⟩
      obtain ⟨b₀, hb₀⟩ := hBne
      let K : Set V :=
        {v | ∃ hv : v ∈ T'ᶜ, (G.induce T'ᶜ).Reachable ⟨b₀, hb₀.1⟩ ⟨v, hv⟩}
      have hKB : K ⊆ B := by
        intro v ⟨hvT, ⟨q⟩⟩
        by_contra hvnotB
        have hvA : v ∈ A := by
          by_contra hvnotA
          exact hvnotB ⟨hvT, hvnotA⟩
        let SB : Set (T'ᶜ : Set V) := {t | t.1 ∈ B}
        have hnotv : (⟨v, hvT⟩ : ↥(T'ᶜ)) ∉ SB := fun h ↦ h.2 hvA
        obtain ⟨a', ha', b', hb', _, _, hadj⟩ :=
          walk_exists_adj_mem_notMem_sup (S := SB) q hb₀ hnotv
        have hb'A : b'.1 ∈ A := by
          by_contra hb'notA; exact hb' ⟨b'.2, hb'notA⟩
        exact hnoAB b'.1 hb'A a'.1 ha' hadj.symm
      have hKsub : K ⊆ T'ᶜ := fun _ ⟨hv, _⟩ ↦ hv
      have hb₀K : b₀ ∈ K := ⟨hb₀.1, Reachable.refl _⟩
      have hKconn : (G.induce K).Connected := by
        refine { preconnected := fun p₁ p₂ ↦ ?_, nonempty := ⟨⟨b₀, hb₀K⟩⟩ }
        have hto : ∀ t : K, (G.induce K).Reachable ⟨b₀, hb₀K⟩ t := by
          intro t
          obtain ⟨htT, ⟨q⟩⟩ := t.2
          have hwalk : ∀ {s r : ↥(T'ᶜ)} (q : (G.induce T'ᶜ).Walk s r)
              (hs : ∀ m ∈ q.support, m.1 ∈ K),
              (G.induce K).Reachable ⟨s.1, hs s q.start_mem_support⟩
                ⟨r.1, hs r q.end_mem_support⟩ := by
            intro s r q
            induction q with
            | nil => intro _; exact Reachable.refl _
            | @cons m₁ m₂ m₃ h₁₂ q' ih =>
              intro hs
              have hstep : (G.induce K).Adj ⟨m₁.1, hs m₁ List.mem_cons_self⟩
                  ⟨m₂.1, hs m₂ (List.mem_cons_of_mem _ q'.start_mem_support)⟩ := h₁₂
              exact (Adj.reachable hstep).trans
                (ih (fun m hm ↦ hs m (List.mem_cons_of_mem _ hm)))
          exact hwalk q (fun m hm ↦ ⟨m.2, ⟨q.takeUntil m hm⟩⟩)
        exact (hto p₁).symm.trans (hto p₂)
      refine ⟨K, hKsub, ⟨b₀, hb₀K⟩, hKconn, fun a ha b hb hadj ↦ ?_,
        fun hxK ↦ hxyB.1 (hKB hxK), fun hyK ↦ hxyB.2 (hKB hyK)⟩
      obtain ⟨haT, hab₀⟩ := ha
      exact hb.2 ⟨hb.1, hab₀.trans (Adj.reachable (G := G.induce T'ᶜ) (u := ⟨a, haT⟩)
        (v := ⟨b, hb.1⟩) hadj)⟩
  obtain ⟨K, hKsub, hKne, hKconn, hnoK, hxK, hyK⟩ := hex_K
  -- K ⊆ {x, y, w}ᶜ = C ∪ D
  have hKsubXYW : K ⊆ ({x, y, w} : Set V)ᶜ := by
    intro v hv
    rintro (rfl | rfl | rfl)
    · exact hxK hv
    · exact hyK hv
    · exact hKsub hv (Or.inl rfl)
  -- Since G.induce K is connected and there are no edges between C and D, K ⊆ C or K ⊆ D
  have hKsplit : K ⊆ C ∨ K ⊆ ({x, y, w} : Set V)ᶜ \ C := by
    obtain ⟨k₀, hk₀⟩ := hKne
    by_cases hk₀C : k₀ ∈ C
    · left
      intro v hv
      by_contra hvnotC
      obtain ⟨q⟩ := hKconn ⟨k₀, hk₀⟩ ⟨v, hv⟩
      let SC : Set K := {t | t.1 ∈ C}
      obtain ⟨a', ha', b', hb', _, _, hadj⟩ :=
        walk_exists_adj_mem_notMem_sup (S := SC) q hk₀C hvnotC
      exact hnoCD a'.1 ha' b'.1 ⟨hKsubXYW b'.2, hb'⟩ hadj
    · right
      intro v hv
      refine ⟨hKsubXYW hv, fun hvC ↦ ?_⟩
      obtain ⟨q⟩ := hKconn ⟨v, hv⟩ ⟨k₀, hk₀⟩
      let SC : Set K := {t | t.1 ∈ C}
      obtain ⟨a', ha', b', hb', _, _, hadj⟩ :=
        walk_exists_adj_mem_notMem_sup (S := SC) q hvC hk₀C
      exact hnoCD a'.1 ha' b'.1 ⟨hKsubXYW b'.2, hb'⟩ hadj
  rcases hKsplit with hKC | hKD
  · -- Case K ⊆ C: u ∈ C \ K gives K.ncard < C.ncard, contradicting minimality!
    have hu_notK : u ∉ K := fun huK ↦ hKsub huK (Or.inr (Or.inl rfl))
    have hKlt : K.ncard < C.ncard := by
      have hss : K ⊂ C := ⟨hKC, fun hCK ↦ hu_notK (hCK huC)⟩
      exact Set.ncard_lt_ncard hss (Set.toFinite C)
    -- T'ᶜ \ K is nonempty because at least one of x, y is ≠ z (and both ∉ {w, u} and ∉ K)
    have hcomp_ne : (T'ᶜ \ K).Nonempty := by
      by_cases hxz : x = z
      · refine ⟨y, ⟨?_, hyK⟩⟩
        rintro (rfl | rfl | rfl)
        · exact hwy rfl
        · exact hCsub huC (Or.inr (Or.inl rfl))
        · exact hxy.ne hxz
      · refine ⟨x, ⟨?_, hxK⟩⟩
        rintro (rfl | rfl | rfl)
        · exact hwx rfl
        · exact hCsub huC (Or.inl rfl)
        · exact hxz rfl
    have hgoodK : Good w u z K := ⟨hwu, hzw, hzu, hKsub, hKne, hcomp_ne, hKconn, hnoK⟩
    have hle := hmin w u z K hgoodK
    omega
  · -- Case K ⊆ D: G - {w, z} connects k₀ ∈ K to u ∈ C, forcing an illegal edge out of K!
    obtain ⟨k₀, hk₀⟩ := hKne
    have hk₀WZ : k₀ ∈ ({w, z} : Set V)ᶜ := by
      rintro (rfl | rfl)
      · exact hKsub hk₀ (Or.inl rfl)
      · exact hKsub hk₀ (Or.inr (Or.inr rfl))
    have huWZ : u ∈ ({w, z} : Set V)ᶜ := by
      rintro (rfl | rfl)
      · exact hwu.ne rfl
      · exact hzu rfl
    have hconnWZ : (G.induce ({w, z} : Set V)ᶜ).Connected :=
      connected_induce_compl_pair_of_threeConnected h3 w z
    obtain ⟨q⟩ := hconnWZ ⟨k₀, hk₀WZ⟩ ⟨u, huWZ⟩
    let SK : Set (({w, z} : Set V)ᶜ : Set V) := {t | t.1 ∈ K}
    have hu_notK : (⟨u, huWZ⟩ : ↥(({w, z} : Set V)ᶜ)) ∉ SK := fun huK ↦
      hKsub huK (Or.inr (Or.inl rfl))
    obtain ⟨a', ha', b', hb', _, _, hadj⟩ :=
      walk_exists_adj_mem_notMem_sup (S := SK) q hk₀ hu_notK
    by_cases hbu : b'.1 = u
    · exact hnoCD u huC a'.1 (hKD ha') (hbu ▸ hadj.symm)
    · have hbT' : b'.1 ∈ T'ᶜ \ K := by
        refine ⟨?_, hb'⟩
        rintro (h1 | h2 | h3)
        · exact b'.2 (Or.inl h1)
        · exact hbu h2
        · exact b'.2 (Or.inr h3)
      exact hnoK a'.1 ha' b'.1 hbT' hadj

end TutteContractible

/-! ### Section 2: Base Case $K_4$ -/

section BaseCaseK4

/-- Explicit cyclic neighbor rotation for the spherical embedding of the complete graph $K_4$
on `Fin 4`. -/
def k4RotFun (u v : Fin 4) : Fin 4 :=
  match u.1, v.1 with
  | 0, 1 => 2 | 0, 2 => 3 | 0, _ => 1
  | 1, 0 => 3 | 1, 3 => 2 | 1, _ => 0
  | 2, 0 => 1 | 2, 1 => 3 | 2, _ => 0
  | _, 0 => 2 | _, 2 => 1 | _, _ => 0

lemma k4RotFun_ne (u v : Fin 4) (h : u ≠ v) : u ≠ k4RotFun u v := by
  fin_cases u <;> fin_cases v <;> simp_all [k4RotFun]

lemma k4RotFun_cube (u v : Fin 4) (h : u ≠ v) :
    k4RotFun u (k4RotFun u (k4RotFun u v)) = v := by
  fin_cases u <;> fin_cases v <;> simp_all [k4RotFun]

lemma k4RotFun_sameOrbit (u v₁ v₂ : Fin 4) (h1 : u ≠ v₁) (h2 : u ≠ v₂) :
    v₂ = v₁ ∨ v₂ = k4RotFun u v₁ ∨ v₂ = k4RotFun u (k4RotFun u v₁) := by
  fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;> simp_all [k4RotFun]

/-- Explicit spherical rotation map on `completeGraph (Fin 4)` with $4$ triangular faces. -/
def completeGraphFin4Map : RotationMap (completeGraph (Fin 4)) where
  rot :=
    { toFun := fun d ↦ ⟨(d.fst, k4RotFun d.fst d.snd), k4RotFun_ne d.fst d.snd d.adj⟩
      invFun := fun d ↦ ⟨(d.fst, k4RotFun d.fst (k4RotFun d.fst d.snd)),
        k4RotFun_ne d.fst _ (k4RotFun_ne d.fst d.snd d.adj)⟩
      left_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (k4RotFun_cube d.fst d.snd d.adj))
      right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (k4RotFun_cube d.fst d.snd d.adj)) }
  fst_rot := fun _ ↦ rfl
  sameCycle_rot := fun {d₁ d₂} hfst ↦ by
    rcases k4RotFun_sameOrbit d₁.fst d₁.snd d₂.snd d₁.adj (hfst ▸ d₂.adj) with
      h0 | h1 | h2
    · exact ⟨0, Dart.ext _ _ (Prod.ext hfst h0.symm)⟩
    · exact ⟨1, Dart.ext _ _ (Prod.ext hfst h1.symm)⟩
    · refine ⟨2, Dart.ext _ _ (Prod.ext hfst ?_)⟩
      exact h2.symm

private def k4FaceIdx (u v : Fin 4) : Fin 4 :=
  match u.1, v.1 with
  | 0, 1 => 2 | 1, 3 => 2 | 3, 0 => 2
  | 0, 2 => 3 | 2, 1 => 3 | 1, 0 => 3
  | 0, 3 => 1 | 3, 2 => 1 | 2, 0 => 1
  | _, _ => 0

private lemma k4FaceIdx_facePerm (d : (completeGraph (Fin 4)).Dart) :
    k4FaceIdx (completeGraphFin4Map.facePerm d).fst (completeGraphFin4Map.facePerm d).snd =
      k4FaceIdx d.fst d.snd := by
  rcases d with ⟨⟨u, v⟩, huv⟩
  fin_cases u <;> fin_cases v <;> first | exact (huv rfl).elim | rfl

private def k4FaceRep : Fin 4 → (completeGraph (Fin 4)).Dart
  | ⟨0, _⟩ => ⟨(1, 2), by decide⟩
  | ⟨1, _⟩ => ⟨(0, 3), by decide⟩
  | ⟨2, _⟩ => ⟨(0, 1), by decide⟩
  | ⟨3, _⟩ => ⟨(0, 2), by decide⟩

private lemma k4FaceIdx_rep (i : Fin 4) :
    k4FaceIdx (k4FaceRep i).fst (k4FaceRep i).snd = i := by
  fin_cases i <;> rfl

private lemma k4Face_sameCycle (d : (completeGraph (Fin 4)).Dart) :
    completeGraphFin4Map.facePerm.SameCycle (k4FaceRep (k4FaceIdx d.fst d.snd)) d := by
  rcases d with ⟨⟨u, v⟩, huv⟩
  have h0 : ∀ (a b : (completeGraph (Fin 4)).Dart), a.toProd = b.toProd →
      completeGraphFin4Map.facePerm.SameCycle a b := fun a b h ↦
    ⟨0, Dart.ext _ _ h⟩
  have h1 : ∀ (a b : (completeGraph (Fin 4)).Dart),
      (completeGraphFin4Map.facePerm a).toProd = b.toProd →
      completeGraphFin4Map.facePerm.SameCycle a b := fun a b h ↦
    ⟨1, Dart.ext _ _ h⟩
  have h2 : ∀ (a b : (completeGraph (Fin 4)).Dart),
      (completeGraphFin4Map.facePerm (completeGraphFin4Map.facePerm a)).toProd = b.toProd →
      completeGraphFin4Map.facePerm.SameCycle a b := fun a b h ↦
    ⟨2, Dart.ext _ _ h⟩
  fin_cases u <;> fin_cases v
  · exact (huv rfl).elim
  · exact h0 _ _ rfl
  · exact h0 _ _ rfl
  · exact h0 _ _ rfl
  · exact h2 _ _ rfl
  · exact (huv rfl).elim
  · exact h0 _ _ rfl
  · exact h1 _ _ rfl
  · exact h2 _ _ rfl
  · exact h1 _ _ rfl
  · exact (huv rfl).elim
  · exact h1 _ _ rfl
  · exact h2 _ _ rfl
  · exact h2 _ _ rfl
  · exact h1 _ _ rfl
  · exact (huv rfl).elim

theorem isSpherical_completeGraphFin4Map : completeGraphFin4Map.IsSpherical := by
  classical
  have hconn : (completeGraph (Fin 4)).Connected := by
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
    by_cases h : u = v
    · subst h; exact Reachable.refl _
    · exact Adj.reachable h
  let _ : Nonempty (completeGraph (Fin 4)).Dart := ⟨⟨(0, 1), by decide⟩⟩
  rw [RotationMap.isSpherical_iff_of_connected _ hconn]
  have hrot : orbitCount completeGraphFin4Map.rot = 4 := by
    have h1 := completeGraphFin4Map.orbitCount_rot_eq_card (fun v ↦ by
      fin_cases v
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩)
    simpa using h1
  have hdart : Nat.card (completeGraph (Fin 4)).Dart = 12 := by
    let e : (completeGraph (Fin 4)).Dart ≃ {p : Fin 4 × Fin 4 // p.1 ≠ p.2} :=
      { toFun := fun d ↦ ⟨d.toProd, d.adj⟩
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  have hedge : orbitCount (completeGraph (Fin 4)).paDartSymm = 6 := by
    have h2 := RotationMap.two_mul_card_edgeSet_eq_card_dart (completeGraph (Fin 4))
    rw [← RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet, hdart] at h2
    omega
  have hface : orbitCount completeGraphFin4Map.facePerm = 4 := by
    let idxQ : Quotient (Equiv.Perm.SameCycle.setoid completeGraphFin4Map.facePerm) → Fin 4 :=
      Quotient.lift (fun d ↦ k4FaceIdx d.fst d.snd) (by
        intro d₁ d₂ hsc
        obtain ⟨k, rfl⟩ := hsc
        have hz : ∀ n : ℤ,
            k4FaceIdx ((completeGraphFin4Map.facePerm ^ n) d₁).fst
              ((completeGraphFin4Map.facePerm ^ n) d₁).snd = k4FaceIdx d₁.fst d₁.snd := by
          intro n
          induction n using Int.induction_on with
          | zero => rfl
          | succ m ih =>
            rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply,
              k4FaceIdx_facePerm, ih]
          | pred m ih =>
            rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
            have hstep := k4FaceIdx_facePerm (completeGraphFin4Map.facePerm⁻¹
              ((completeGraphFin4Map.facePerm ^ (- (m : ℤ))) d₁))
            rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hstep
            exact hstep.symm.trans ih
        exact (hz k).symm)
    let e : Quotient (Equiv.Perm.SameCycle.setoid completeGraphFin4Map.facePerm) ≃ Fin 4 :=
      { toFun := idxQ
        invFun := fun i ↦ Quotient.mk _ (k4FaceRep i)
        left_inv := fun q ↦ by
          obtain ⟨d, rfl⟩ := Quotient.exists_rep q
          exact Quotient.sound (k4Face_sameCycle d)
        right_inv := fun i ↦ k4FaceIdx_rep i }
    rw [orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Every finite $3$-connected graph on $4$ vertices is isomorphic to $K_4$ and thus admits a
spherical rotation map. -/
theorem exists_spherical_rotationMap_of_card_four {V : Type u} [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (h4 : Nat.card V = 4) :
    ∃ M : RotationMap G, M.IsSpherical := by
  cases nonempty_fintype V
  classical
  have h4' : Fintype.card V = 4 := by rwa [Nat.card_eq_fintype_card] at h4
  have htop : ∀ u v : V, u ≠ v → G.Adj u v := by
    intro u v huv
    have hdeg := h3.three_le_degree_of_three u
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun w hw ↦
      Finset.mem_erase.mpr ⟨((mem_neighborFinset G u w).mp hw).ne.symm, Finset.mem_univ w⟩
    have hcard_er : (Finset.univ.erase u).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
    have hcard_nb : (G.neighborFinset u).card = 3 := by
      rw [card_neighborFinset_eq_degree]
      have hle := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree] at hle
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hv : v ∈ G.neighborFinset u := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    exact (mem_neighborFinset G u v).mp hv
  let eV : Fin 4 ≃ V := (Fintype.equivFinOfCardEq h4').symm
  let eG : completeGraph (Fin 4) ≃g G :=
    { toEquiv := eV
      map_rel_iff' := by
        intro a b
        exact ⟨fun h ↦ eV.injective.ne_iff.mp h.ne, fun h ↦ htop _ _ (eV.injective.ne h)⟩ }
  exact ⟨completeGraphFin4Map.mapIso eG, isSpherical_completeGraphFin4Map.mapIso eG⟩

end BaseCaseK4

/-! ### Section 3: Cyclic Arc Split Lemma on `Fin k` -/

section CyclicArcSplit

/-- Forward cyclic distance from `a` to `b` on `Fin k`. -/
def cyclicDist (k : ℕ) (a b : Fin k) : ℕ :=
  (b.1 + k - a.1) % k

lemma cyclicDist_def {k : ℕ} (a b : Fin k) :
    cyclicDist k a b = (b.1 + k - a.1) % k := rfl

@[simp]
lemma cyclicDist_self {k : ℕ} (a : Fin k) : cyclicDist k a a = 0 := by
  simp only [cyclicDist]
  rw [Nat.add_sub_cancel_left]
  exact Nat.mod_self k

lemma cyclicDist_lt {k : ℕ} (a b : Fin k) : cyclicDist k a b < k :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 a))

lemma cyclicDist_eq_zero_iff {k : ℕ} (a b : Fin k) : cyclicDist k a b = 0 ↔ b = a := by
  have ha := a.2
  have hb := b.2
  simp only [cyclicDist]
  constructor
  · intro h
    apply Fin.ext
    by_cases hle : a.1 ≤ b.1
    · have h1 : b.1 + k - a.1 = (b.1 - a.1) + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro rfl
    rw [Nat.add_sub_cancel_left, Nat.mod_self]

/-- Cyclic shift on `Fin k`: `paRotF r i = (i + r) mod k`. -/
def paRotF {k : ℕ} (r : Fin k) : Fin k ≃ Fin k where
  toFun i := ⟨(i.1 + r.1) % k,
    Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 r)⟩
  invFun i := ⟨(i.1 + k - r.1) % k,
    Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 r)⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.2; have hr := r.2
    by_cases h : i.1 + r.1 < k
    · have h1 : (i.1 + r.1) % k = i.1 + r.1 := Nat.mod_eq_of_lt h
      rw [h1, show i.1 + r.1 + k - r.1 = i.1 + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h1 : (i.1 + r.1) % k = i.1 + r.1 - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, show i.1 + r.1 - k + k - r.1 = i.1 by omega, Nat.mod_eq_of_lt hi]
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.2; have hr := r.2
    by_cases h : r.1 ≤ i.1
    · have h1 : (i.1 + k - r.1) % k = i.1 - r.1 := by
        rw [show i.1 + k - r.1 = (i.1 - r.1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show i.1 - r.1 + r.1 = i.1 by omega, Nat.mod_eq_of_lt hi]
    · have h1 : (i.1 + k - r.1) % k = i.1 + k - r.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show i.1 + k - r.1 + r.1 = i.1 + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]

lemma rotFin_apply_val {k : ℕ} (r i : Fin k) :
    (paRotF r i).1 = (i.1 + r.1) % k := rfl

lemma rotFin_symm_apply_val {k : ℕ} (r i : Fin k) :
    ((paRotF r).symm i).1 = (i.1 + k - r.1) % k := rfl

lemma cyclicDist_rotFin {k : ℕ} (r a b : Fin k) :
    cyclicDist k (paRotF r a) (paRotF r b) = cyclicDist k a b := by
  have ha := a.2; have hb := b.2; have hr := r.2
  simp only [cyclicDist, paRotF, Equiv.coe_fn_mk]
  have hmod : ∀ n : ℕ, (n + k) % k = n % k := fun n ↦ Nat.add_mod_right n k
  by_cases h1 : a.1 + r.1 < k <;> by_cases h2 : b.1 + r.1 < k
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    congr 1; omega
  · have hb' : (b.1 + r.1) % k = b.1 + r.1 - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt h1, hb']
    have hle : a.1 + r.1 ≤ b.1 + r.1 := by omega
    rw [show b.1 + r.1 - k + k - (a.1 + r.1) = b.1 - a.1 by omega,
      show b.1 + k - a.1 = (b.1 - a.1) + k by omega, hmod]
  · have ha' : (a.1 + r.1) % k = a.1 + r.1 - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha', Nat.mod_eq_of_lt h2]
    have hlt : b.1 + r.1 < a.1 + r.1 := by omega
    rw [show b.1 + r.1 + k - (a.1 + r.1 - k) = (b.1 + k - a.1) + k by omega, hmod]
  · have ha' : (a.1 + r.1) % k = a.1 + r.1 - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hb' : (b.1 + r.1) % k = b.1 + r.1 - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha', hb']
    congr 1; omega

private lemma rotFin_lt_of_lt_lt {k : ℕ} (r : Fin k) {x y : Fin k} (hxy : x < y) :
    (paRotF r x < paRotF r y) ↔ (x.1 + r.1 < k ↔ y.1 + r.1 < k) := by
  have hx := x.2; have hy := y.2; have hr := r.2
  have hxy' : x.1 < y.1 := hxy
  change (x.1 + r.1) % k < (y.1 + r.1) % k ↔ _
  by_cases h1 : x.1 + r.1 < k <;> by_cases h2 : y.1 + r.1 < k
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; simp [h1, h2, hxy']
  · have hy' : (y.1 + r.1) % k = y.1 + r.1 - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt h1, hy']
    simp only [h1, h2, iff_false, not_true_eq_false, iff_false, not_lt]
    omega
  · omega
  · have hx' : (x.1 + r.1) % k = x.1 + r.1 - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hy' : (y.1 + r.1) % k = y.1 + r.1 - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hx', hy']
    simp only [h1, h2, iff_self, iff_true]
    omega

private lemma no3_rotFin {k : ℕ} (r : Fin k) {A B : Fin k → Prop}
    (hno3 : ¬ ∃ i₀ i₁ i₂ : Fin k, i₀ < i₁ ∧ i₁ < i₂ ∧
      (A i₀ ∧ B i₀) ∧ (A i₁ ∧ B i₁) ∧ (A i₂ ∧ B i₂)) :
    ¬ ∃ i₀ i₁ i₂ : Fin k, i₀ < i₁ ∧ i₁ < i₂ ∧
      (A (paRotF r i₀) ∧ B (paRotF r i₀)) ∧ (A (paRotF r i₁) ∧ B (paRotF r i₁)) ∧
      (A (paRotF r i₂) ∧ B (paRotF r i₂)) := by
  rintro ⟨i₀, i₁, i₂, h01, h12, c0, c1, c2⟩
  let j₀ := paRotF r i₀; let j₁ := paRotF r i₁; let j₂ := paRotF r i₂
  by_cases h0 : i₀.1 + r.1 < k
  · by_cases h1 : i₁.1 + r.1 < k
    · by_cases h2 : i₂.1 + r.1 < k
      · exact hno3 ⟨j₀, j₁, j₂, (rotFin_lt_of_lt_lt r h01).mpr (by simp [h0, h1]),
          (rotFin_lt_of_lt_lt r h12).mpr (by simp [h1, h2]), c0, c1, c2⟩
      · exact hno3 ⟨j₂, j₀, j₁, by
            have hnot := (rotFin_lt_of_lt_lt r (lt_trans h01 h12)).not.mpr (by simp [h0, h2])
            exact lt_of_le_of_ne (le_of_not_gt hnot)
              (fun heq ↦ (lt_trans h01 h12).ne' ((paRotF r).injective heq)),
          (rotFin_lt_of_lt_lt r h01).mpr (by simp [h0, h1]), c2, c0, c1⟩
    · have h2 : ¬ (i₂.1 + r.1 < k) := by have : i₁.1 < i₂.1 := h12; omega
      exact hno3 ⟨j₁, j₂, j₀, (rotFin_lt_of_lt_lt r h12).mpr (by simp [h1, h2]),
        by
          have hnot := (rotFin_lt_of_lt_lt r (lt_trans h01 h12)).not.mpr (by simp [h0, h2])
          exact lt_of_le_of_ne (le_of_not_gt hnot)
            (fun heq ↦ (lt_trans h01 h12).ne' ((paRotF r).injective heq)), c1, c2, c0⟩
  · have h1 : ¬ (i₁.1 + r.1 < k) := by have : i₀.1 < i₁.1 := h01; omega
    have h2 : ¬ (i₂.1 + r.1 < k) := by have : i₁.1 < i₂.1 := h12; omega
    exact hno3 ⟨j₀, j₁, j₂, (rotFin_lt_of_lt_lt r h01).mpr (by simp [h0, h1]),
      (rotFin_lt_of_lt_lt r h12).mpr (by simp [h1, h2]), c0, c1, c2⟩

private lemma no4_rotFin {k : ℕ} (r : Fin k) {A B : Fin k → Prop}
    (hno4 : ¬ ∃ i₀ i₁ i₂ i₃ : Fin k, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
      ((A i₀ ∧ B i₁ ∧ A i₂ ∧ B i₃) ∨ (B i₀ ∧ A i₁ ∧ B i₂ ∧ A i₃))) :
    ¬ ∃ i₀ i₁ i₂ i₃ : Fin k, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
      ((A (paRotF r i₀) ∧ B (paRotF r i₁) ∧ A (paRotF r i₂) ∧ B (paRotF r i₃)) ∨
       (B (paRotF r i₀) ∧ A (paRotF r i₁) ∧ B (paRotF r i₂) ∧ A (paRotF r i₃))) := by
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, halt⟩
  let j₀ := paRotF r i₀; let j₁ := paRotF r i₁
  let j₂ := paRotF r i₂; let j₃ := paRotF r i₃
  have hgt : ∀ {a b : Fin k}, a < b → a.1 + r.1 < k → ¬ (b.1 + r.1 < k) →
      paRotF r b < paRotF r a := by
    intro a b hab ha hb
    have hnot := (rotFin_lt_of_lt_lt r hab).not.mpr (by simp [ha, hb])
    exact lt_of_le_of_ne (le_of_not_gt hnot) (fun heq ↦ hab.ne' ((paRotF r).injective heq))
  have hlt : ∀ {a b : Fin k}, a < b → (a.1 + r.1 < k ↔ b.1 + r.1 < k) →
      paRotF r a < paRotF r b := fun hab h ↦ (rotFin_lt_of_lt_lt r hab).mpr h
  have h02 := lt_trans h01 h12
  have h03 := lt_trans h02 h23
  by_cases h0 : i₀.1 + r.1 < k
  · by_cases h1 : i₁.1 + r.1 < k
    · by_cases h2 : i₂.1 + r.1 < k
      · by_cases h3 : i₃.1 + r.1 < k
        · exact hno4 ⟨j₀, j₁, j₂, j₃, hlt h01 (by simp [h0, h1]),
            hlt h12 (by simp [h1, h2]), hlt h23 (by simp [h2, h3]), halt⟩
        · exact hno4 ⟨j₃, j₀, j₁, j₂, hgt h03 h0 h3, hlt h01 (by simp [h0, h1]),
            hlt h12 (by simp [h1, h2]), by
              rcases halt with ⟨a0, b1, a2, b3⟩ | ⟨b0, a1, b2, a3⟩
              · exact Or.inr ⟨b3, a0, b1, a2⟩
              · exact Or.inl ⟨a3, b0, a1, b2⟩⟩
      · have h3 : ¬ (i₃.1 + r.1 < k) := by have : i₂.1 < i₃.1 := h23; omega
        exact hno4 ⟨j₂, j₃, j₀, j₁, hlt h23 (by simp [h2, h3]), hgt h03 h0 h3,
          hlt h01 (by simp [h0, h1]), by
            rcases halt with ⟨a0, b1, a2, b3⟩ | ⟨b0, a1, b2, a3⟩
            · exact Or.inl ⟨a2, b3, a0, b1⟩
            · exact Or.inr ⟨b2, a3, b0, a1⟩⟩
    · have h2 : ¬ (i₂.1 + r.1 < k) := by have : i₁.1 < i₂.1 := h12; omega
      have h3 : ¬ (i₃.1 + r.1 < k) := by have : i₂.1 < i₃.1 := h23; omega
      exact hno4 ⟨j₁, j₂, j₃, j₀, hlt h12 (by simp [h1, h2]), hlt h23 (by simp [h2, h3]),
        hgt h03 h0 h3, by
          rcases halt with ⟨a0, b1, a2, b3⟩ | ⟨b0, a1, b2, a3⟩
          · exact Or.inr ⟨b1, a2, b3, a0⟩
          · exact Or.inl ⟨a1, b2, a3, b0⟩⟩
  · have h1 : ¬ (i₁.1 + r.1 < k) := by have : i₀.1 < i₁.1 := h01; omega
    have h2 : ¬ (i₂.1 + r.1 < k) := by have : i₁.1 < i₂.1 := h12; omega
    have h3 : ¬ (i₃.1 + r.1 < k) := by have : i₂.1 < i₃.1 := h23; omega
    exact hno4 ⟨j₀, j₁, j₂, j₃, hlt h01 (by simp [h0, h1]),
      hlt h12 (by simp [h1, h2]), hlt h23 (by simp [h2, h3]), halt⟩

/-- **Cyclic Arc Split Lemma on `Fin k`.** If two covering predicates `A, B` on `Fin k` ($k \ge 2$)
are both nonempty, share at most $2$ indices, and admit no alternating $4$-tuple, then there exist
`a ≠ b` partitioning `Fin k` into `[a, b) ⊆ A` and `[b, a) ⊆ B` with `A ∩ B ⊆ {a, b}`. -/
lemma exists_cyclic_arc_split {k : ℕ} (hk : 2 ≤ k) (A B : Fin k → Prop)
    (hcov : ∀ i, A i ∨ B i) (hA : ∃ i, A i) (hB : ∃ i, B i)
    (hno3 : ¬ ∃ i₀ i₁ i₂ : Fin k, i₀ < i₁ ∧ i₁ < i₂ ∧
      (A i₀ ∧ B i₀) ∧ (A i₁ ∧ B i₁) ∧ (A i₂ ∧ B i₂))
    (hno4 : ¬ ∃ i₀ i₁ i₂ i₃ : Fin k, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
      ((A i₀ ∧ B i₁ ∧ A i₂ ∧ B i₃) ∨ (B i₀ ∧ A i₁ ∧ B i₂ ∧ A i₃))) :
    ∃ a b : Fin k, a ≠ b ∧
      (∀ i : Fin k, cyclicDist k a i < cyclicDist k a b → A i) ∧
      (∀ i : Fin k, cyclicDist k a b ≤ cyclicDist k a i → B i) ∧
      (∀ i : Fin k, A i ∧ B i → i = a ∨ i = b) := by
  classical
  have hkpos : 0 < k := by omega
  -- Helper: transport a split back along paRotF r
  have hlift : ∀ (r : Fin k),
      (∃ a' b' : Fin k, a' ≠ b' ∧
        (∀ i, cyclicDist k a' i < cyclicDist k a' b' → A (paRotF r i)) ∧
        (∀ i, cyclicDist k a' b' ≤ cyclicDist k a' i → B (paRotF r i)) ∧
        (∀ i, A (paRotF r i) ∧ B (paRotF r i) → i = a' ∨ i = b')) →
      ∃ a b : Fin k, a ≠ b ∧
        (∀ i, cyclicDist k a i < cyclicDist k a b → A i) ∧
        (∀ i, cyclicDist k a b ≤ cyclicDist k a i → B i) ∧
        (∀ i, A i ∧ B i → i = a ∨ i = b) := by
    rintro r ⟨a', b', hne', h1, h2, h3⟩
    refine ⟨paRotF r a', paRotF r b', (paRotF r).injective.ne hne', ?_, ?_, ?_⟩
    · intro i hlt
      have heq : i = paRotF r ((paRotF r).symm i) := ((paRotF r).apply_symm_apply i).symm
      rw [heq] at hlt ⊢
      rw [cyclicDist_rotFin, cyclicDist_rotFin] at hlt
      exact h1 _ hlt
    · intro i hle
      have heq : i = paRotF r ((paRotF r).symm i) := ((paRotF r).apply_symm_apply i).symm
      rw [heq] at hle ⊢
      rw [cyclicDist_rotFin, cyclicDist_rotFin] at hle
      exact h2 _ hle
    · intro i hi
      have heq : i = paRotF r ((paRotF r).symm i) := ((paRotF r).apply_symm_apply i).symm
      rw [heq] at hi ⊢
      rcases h3 _ hi with h | h <;> simp [h]
  -- Case split on whether A ∩ B has ≥ 2 elements, = 1 element, or 0 elements
  by_cases h2 : ∃ p q : Fin k, p < q ∧ (A p ∧ B p) ∧ (A q ∧ B q)
  · obtain ⟨p, q, hpq, hp, hq⟩ := h2
    have huniq : ∀ i : Fin k, A i ∧ B i → i = p ∨ i = q := by
      intro i hi
      by_contra hnot
      push Not at hnot
      obtain ⟨hip, hiq⟩ := hnot
      rcases lt_or_gt_of_ne hip with h1 | h1
      · exact hno3 ⟨i, p, q, h1, hpq, hi, hp, hq⟩
      · rcases lt_or_gt_of_ne hiq with h2 | h2
        · exact hno3 ⟨p, i, q, h1, h2, hp, hi, hq⟩
        · exact hno3 ⟨p, q, i, hpq, h2, hp, hq, hi⟩
    have hnot_both_in : ¬ (∃ r₁ r₂ : Fin k, p < r₁ ∧ r₁ < q ∧ p < r₂ ∧ r₂ < q ∧
        (A r₁ ∧ ¬ B r₁) ∧ (¬ A r₂ ∧ B r₂)) := by
      rintro ⟨r₁, r₂, hpr₁, hr₁q, hpr₂, hr₂q, ⟨ha₁, hnb₁⟩, ⟨hna₂, hb₂⟩⟩
      have hne : r₁ ≠ r₂ := fun h ↦ hna₂ (h ▸ ha₁)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno4 ⟨p, r₁, r₂, q, hpr₁, hlt, hr₂q,
          Or.inr ⟨hp.2, ha₁, hb₂, hq.1⟩⟩
      · exact hno4 ⟨p, r₂, r₁, q, hpr₂, hgt, hr₁q,
          Or.inl ⟨hp.1, hb₂, ha₁, hq.2⟩⟩
    have hnot_same_A : ¬ (∃ r₁ r₂ : Fin k, p < r₁ ∧ r₁ < q ∧
        (r₂ < p ∨ q < r₂) ∧ A r₁ ∧ A r₂) := by
      rintro ⟨r₁, r₂, hpr₁, hr₁q, hr₂ | hr₂, ha₁, ha₂⟩
      · exact hno4 ⟨r₂, p, r₁, q, hr₂, hpr₁, hr₁q,
          Or.inl ⟨ha₂, hp.2, ha₁, hq.2⟩⟩
      · exact hno4 ⟨p, r₁, q, r₂, hpr₁, hr₁q, hr₂,
          Or.inr ⟨hp.2, ha₁, hq.2, ha₂⟩⟩
    have hnot_same_B : ¬ (∃ r₁ r₂ : Fin k, p < r₁ ∧ r₁ < q ∧
        (r₂ < p ∨ q < r₂) ∧ B r₁ ∧ B r₂) := by
      rintro ⟨r₁, r₂, hpr₁, hr₁q, hr₂ | hr₂, hb₁, hb₂⟩
      · exact hno4 ⟨r₂, p, r₁, q, hr₂, hpr₁, hr₁q,
          Or.inr ⟨hb₂, hp.1, hb₁, hq.1⟩⟩
      · exact hno4 ⟨p, r₁, q, r₂, hpr₁, hr₁q, hr₂,
          Or.inl ⟨hp.1, hb₁, hq.1, hb₂⟩⟩
    -- Either (p, q) ⊆ A ∧ (q, p) ⊆ B, or (p, q) ⊆ B ∧ (q, p) ⊆ A
    have hor : ((∀ i, p < i → i < q → A i) ∧ (∀ i, i < p ∨ q < i → B i)) ∨
        ((∀ i, p < i → i < q → B i) ∧ (∀ i, i < p ∨ q < i → A i)) := by
      by_cases hexA_in : ∃ r, p < r ∧ r < q ∧ A r
      · left
        obtain ⟨r₁, hpr₁, hr₁q, ha₁⟩ := hexA_in
        refine ⟨fun i hpi hiq ↦ ?_, fun i hi ↦ ?_⟩
        · by_contra hni
          have hbi : B i := (hcov i).resolve_left hni
          have hnbr₁ : ¬ B r₁ := fun hbr₁ ↦ by
            rcases huniq r₁ ⟨ha₁, hbr₁⟩ with rfl | rfl <;> omega
          exact hnot_both_in
            ⟨r₁, i, hpr₁, hr₁q, hpi, hiq, ⟨ha₁, hnbr₁⟩, ⟨hni, hbi⟩⟩
        · by_contra hni
          exact hnot_same_A ⟨r₁, i, hpr₁, hr₁q, hi, ha₁, (hcov i).resolve_right hni⟩
      · by_cases hexB_in : ∃ r, p < r ∧ r < q ∧ B r
        · right
          obtain ⟨r₁, hpr₁, hr₁q, hb₁⟩ := hexB_in
          refine ⟨fun i hpi hiq ↦
              (hcov i).resolve_left (fun ha ↦ hexA_in ⟨i, hpi, hiq, ha⟩),
            fun i hi ↦ ?_⟩
          by_contra hni
          exact hnot_same_B ⟨r₁, i, hpr₁, hr₁q, hi, hb₁, (hcov i).resolve_left hni⟩
        · -- Open arc (p, q) is empty! So (q, p) is monochromatic by hno4!
          have hempty : ∀ i, ¬ (p < i ∧ i < q) := fun i ⟨h1, h2⟩ ↦
            (hcov i).elim (fun ha ↦ hexA_in ⟨i, h1, h2, ha⟩)
              (fun hb ↦ hexB_in ⟨i, h1, h2, hb⟩)
          by_cases hexA_out : ∃ r, (r < p ∨ q < r) ∧ A r
          · right
            refine ⟨fun i h1 h2 ↦ (hempty i ⟨h1, h2⟩).elim, fun i hi ↦ ?_⟩
            by_contra hni
            have hbi : B i := (hcov i).resolve_left hni
            obtain ⟨r, hr, har⟩ := hexA_out
            have hne_ri : r ≠ i := fun h ↦ hni (h ▸ har)
            rcases hr with hrp | hqr <;> rcases hi with hip | hqi
            · rcases lt_or_gt_of_ne hne_ri with hlt | hgt
              · exact hno4 ⟨r, i, p, q, hlt, hip, hpq, Or.inl ⟨har, hbi, hp.1, hq.2⟩⟩
              · exact hno4 ⟨i, r, p, q, hgt, hrp, hpq, Or.inr ⟨hbi, har, hp.2, hq.1⟩⟩
            · exact hno4 ⟨r, p, q, i, hrp, hpq, hqi, Or.inl ⟨har, hp.2, hq.1, hbi⟩⟩
            · exact hno4 ⟨i, p, q, r, hip, hpq, hqr, Or.inr ⟨hbi, hp.1, hq.2, har⟩⟩
            · rcases lt_or_gt_of_ne hne_ri with hlt | hgt
              · exact hno4 ⟨p, q, r, i, hpq, hqr, hlt, Or.inl ⟨hp.1, hq.2, har, hbi⟩⟩
              · exact hno4 ⟨p, q, i, r, hpq, hqi, hgt, Or.inr ⟨hp.2, hq.1, hbi, har⟩⟩
          · left
            refine ⟨fun i h1 h2 ↦ (hempty i ⟨h1, h2⟩).elim, fun i hi ↦ ?_⟩
            exact (hcov i).resolve_left (fun ha ↦ hexA_out ⟨i, hi, ha⟩)
    rcases hor with ⟨hin, hout⟩ | ⟨hin, hout⟩
    · refine ⟨p, q, hpq.ne, ?_, ?_, huniq⟩
      · intro i hlt
        have hpq' : p.1 < q.1 := hpq
        have hd_pq : cyclicDist k p q = q.1 - p.1 := by
          simp only [cyclicDist]
          rw [show q.1 + k - p.1 = (q.1 - p.1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hd_pq] at hlt
        by_cases hip : i = p
        · exact hip ▸ hp.1
        · have hi1 : p.1 < i.1 := by
            by_contra hle
            have hd_pi : cyclicDist k p i = i.1 + k - p.1 := by
              simp only [cyclicDist]; exact Nat.mod_eq_of_lt (by omega)
            rw [hd_pi] at hlt; omega
          have hd_pi : cyclicDist k p i = i.1 - p.1 := by
            simp only [cyclicDist]
            rw [show i.1 + k - p.1 = (i.1 - p.1) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hd_pi] at hlt
          exact hin i hi1 (Fin.lt_def.mpr (by omega))
      · intro i hle
        have hpq' : p.1 < q.1 := hpq
        have hd_pq : cyclicDist k p q = q.1 - p.1 := by
          simp only [cyclicDist]
          rw [show q.1 + k - p.1 = (q.1 - p.1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hd_pq] at hle
        by_cases hiq : i = q
        · exact hiq ▸ hq.2
        · by_cases hip : i.1 < p.1
          · exact hout i (Or.inl hip)
          · have hd_pi : cyclicDist k p i = i.1 - p.1 := by
              simp only [cyclicDist]
              rw [show i.1 + k - p.1 = (i.1 - p.1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hd_pi] at hle
            have hqi : q.1 < i.1 := by
              have : i.1 ≠ q.1 := fun h ↦ hiq (Fin.ext h)
              omega
            exact hout i (Or.inr hqi)
    · refine ⟨q, p, hpq.ne', ?_, ?_, fun i hi ↦ (huniq i hi).symm⟩
      · intro i hlt
        have hpq' : p.1 < q.1 := hpq
        have hd_qp : cyclicDist k q p = p.1 + k - q.1 := by
          simp only [cyclicDist]; exact Nat.mod_eq_of_lt (by omega)
        rw [hd_qp] at hlt
        by_cases hiq : i = q
        · exact hiq ▸ hq.1
        · by_cases hqi : q.1 < i.1
          · exact hout i (Or.inr hqi)
          · have hi_lt : i.1 < q.1 := by
              have : i.1 ≠ q.1 := fun h ↦ hiq (Fin.ext h)
              omega
            have hd_qi : cyclicDist k q i = i.1 + k - q.1 := by
              simp only [cyclicDist]; exact Nat.mod_eq_of_lt (by omega)
            rw [hd_qi] at hlt
            exact hout i (Or.inl (Fin.lt_def.mpr (by omega)))
      · intro i hle
        have hpq' : p.1 < q.1 := hpq
        have hd_qp : cyclicDist k q p = p.1 + k - q.1 := by
          simp only [cyclicDist]; exact Nat.mod_eq_of_lt (by omega)
        rw [hd_qp] at hle
        by_cases hip : i = p
        · exact hip ▸ hp.2
        · have hi_lt : i.1 < q.1 := by
            by_contra hge
            have hd_qi : cyclicDist k q i = i.1 - q.1 := by
              simp only [cyclicDist]
              rw [show i.1 + k - q.1 = (i.1 - q.1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hd_qi] at hle; omega
          have hd_qi : cyclicDist k q i = i.1 + k - q.1 := by
            simp only [cyclicDist]; exact Nat.mod_eq_of_lt (by omega)
          rw [hd_qi] at hle
          have hpi : p.1 < i.1 := by
            have : i.1 ≠ p.1 := fun h ↦ hip (Fin.ext h)
            omega
          exact hin i hpi hi_lt
  · -- At most 1 common element
    by_cases h1 : ∃ p : Fin k, A p ∧ B p
    · obtain ⟨p, hp⟩ := h1
      apply hlift p
      let A' : Fin k → Prop := fun i ↦ A (paRotF p i)
      let B' : Fin k → Prop := fun i ↦ B (paRotF p i)
      have hcov' : ∀ i, A' i ∨ B' i := fun i ↦ hcov (paRotF p i)
      have hno4' := no4_rotFin p hno4
      have h0 : A' ⟨0, hkpos⟩ ∧ B' ⟨0, hkpos⟩ := by
        have hrot0 : paRotF p ⟨0, hkpos⟩ = p := by
          apply Fin.ext; simp [paRotF, Nat.mod_eq_of_lt p.2]
        simpa [A', B', hrot0] using hp
      have huniq0 : ∀ i : Fin k, A' i ∧ B' i → i = ⟨0, hkpos⟩ := by
        intro i hi
        by_contra hne0
        have hp_ne : paRotF p i ≠ p := by
          intro h
          have hrot0 : paRotF p ⟨0, hkpos⟩ = p := by
            apply Fin.ext; simp [paRotF, Nat.mod_eq_of_lt p.2]
          exact hne0 ((paRotF p).injective (h.trans hrot0.symm))
        rcases lt_or_gt_of_ne hp_ne with hlt | hgt
        · exact h2 ⟨paRotF p i, p, hlt, hi, hp⟩
        · exact h2 ⟨p, paRotF p i, hgt, hp, hi⟩
      have h0_lt_1 : (⟨0, hkpos⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      by_cases hallA : ∀ i : Fin k, i ≠ ⟨0, hkpos⟩ → A' i
      · refine ⟨⟨1, by omega⟩, ⟨0, hkpos⟩, h0_lt_1.symm, ?_, ?_,
          fun i hi ↦ Or.inr (huniq0 i hi)⟩
        · intro i hlt
          by_cases hi0 : i = ⟨0, hkpos⟩
          · exact hi0 ▸ h0.1
          · exact hallA i hi0
        · intro i hle
          have hd10 : cyclicDist k ⟨1, by omega⟩ ⟨0, hkpos⟩ = k - 1 := by
            simp only [cyclicDist, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [hd10] at hle
          have hi0 : i = ⟨0, hkpos⟩ := by
            by_contra hne
            have hi1 : 1 ≤ i.1 := by
              have : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
              omega
            have hd1i : cyclicDist k ⟨1, by omega⟩ i = i.1 - 1 := by
              simp only [cyclicDist]
              rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hd1i] at hle; omega
          exact hi0 ▸ h0.2
      · by_cases hallB : ∀ i : Fin k, i ≠ ⟨0, hkpos⟩ → B' i
        · refine ⟨⟨0, hkpos⟩, ⟨1, by omega⟩, h0_lt_1, ?_, ?_,
            fun i hi ↦ Or.inl (huniq0 i hi)⟩
          · intro i hlt
            have hd01 : cyclicDist k ⟨0, hkpos⟩ ⟨1, by omega⟩ = 1 := by
              simp only [cyclicDist, Nat.sub_zero, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            have hd0i : cyclicDist k ⟨0, hkpos⟩ i = i.1 := by
              simp only [cyclicDist, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
            rw [hd01, hd0i] at hlt
            have : i = ⟨0, hkpos⟩ := Fin.ext (by dsimp only; omega)
            exact this ▸ h0.1
          · intro i _
            by_cases hi0 : i = ⟨0, hkpos⟩
            · exact hi0 ▸ h0.2
            · exact hallB i hi0
        · -- Both A'\B' and B'\A' are nonempty on {1, ..., k-1}
          have hd0 : ∀ i : Fin k, cyclicDist k ⟨0, hkpos⟩ i = i.1 := fun i ↦ by
            simp only [cyclicDist, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          by_cases h1A : A' ⟨1, by omega⟩
          · have hexB : ∃ n : ℕ, ∃ hn : n < k, 1 ≤ n ∧ B' ⟨n, hn⟩ := by
              push Not at hallA
              obtain ⟨i, hi0, hniA⟩ := hallA
              exact ⟨i.1, i.2, by have : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h); omega,
                (hcov' i).resolve_left hniA⟩
            set bVal := Nat.find hexB
            obtain ⟨hb_lt, hb_ge1, hBb0⟩ := Nat.find_spec hexB
            let b : Fin k := ⟨bVal, hb_lt⟩
            have hBb : B' b := hBb0
            have hb_val : b.1 = bVal := rfl
            have hb_ne0 : (⟨0, hkpos⟩ : Fin k) ≠ b := fun h ↦ by
              have := congrArg Fin.val h; simp [b] at this; omega
            refine ⟨⟨0, hkpos⟩, b, hb_ne0, ?_, ?_, fun i hi ↦ Or.inl (huniq0 i hi)⟩
            · intro i hlt
              rw [hd0, hd0, hb_val] at hlt
              by_cases hi0 : i.1 = 0
              · exact (Fin.ext hi0 : i = ⟨0, hkpos⟩) ▸ h0.1
              · by_contra hniA
                have hBi := (hcov' i).resolve_left hniA
                have hle : bVal ≤ i.1 := Nat.find_min' hexB ⟨i.2, by omega, hBi⟩
                omega
            · intro i hle
              rw [hd0, hd0, hb_val] at hle
              by_cases hib : i = b
              · exact hib ▸ hBb
              · by_contra hniB
                have hAi := (hcov' i).resolve_right hniB
                have h1ltb : (⟨1, by omega⟩ : Fin k) < b := by
                  rw [Fin.lt_def, hb_val]
                  dsimp only
                  by_contra hle1
                  have hb1 : b = ⟨1, by omega⟩ := Fin.ext (by rw [hb_val]; dsimp only; omega)
                  have h0eq := huniq0 ⟨1, by omega⟩ ⟨h1A, hb1 ▸ hBb⟩
                  exact h0_lt_1 h0eq.symm
                have hblti : b < i := by
                  rw [Fin.lt_def, hb_val]
                  have : i.1 ≠ bVal := fun h ↦ hib (Fin.ext h)
                  omega
                exact hno4' ⟨⟨0, hkpos⟩, ⟨1, by omega⟩, b, i,
                  Fin.lt_def.mpr (by dsimp only; omega), h1ltb, hblti,
                  Or.inr ⟨h0.2, h1A, hBb, hAi⟩⟩
          · have h1B : B' ⟨1, by omega⟩ := (hcov' ⟨1, by omega⟩).resolve_left h1A
            have hexA : ∃ n : ℕ, ∃ hn : n < k, 1 ≤ n ∧ A' ⟨n, hn⟩ := by
              push Not at hallB
              obtain ⟨i, hi0, hniB⟩ := hallB
              exact ⟨i.1, i.2, by have : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h); omega,
                (hcov' i).resolve_right hniB⟩
            set aVal := Nat.find hexA
            obtain ⟨ha_lt, ha_ge1, hAa0⟩ := Nat.find_spec hexA
            let a : Fin k := ⟨aVal, ha_lt⟩
            have hAa : A' a := hAa0
            have ha_val : a.1 = aVal := rfl
            have ha_ne0 : a ≠ ⟨0, hkpos⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp [a] at this; omega
            have hda0 : cyclicDist k a ⟨0, hkpos⟩ = k - aVal := by
              simp only [cyclicDist, a, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            refine ⟨a, ⟨0, hkpos⟩, ha_ne0, ?_, ?_, fun i hi ↦ Or.inr (huniq0 i hi)⟩
            · intro i hlt
              rw [hda0] at hlt
              have hge : aVal ≤ i.1 := by
                by_contra hlt_a
                have hdi : cyclicDist k a i = i.1 + k - aVal := by
                  simp only [cyclicDist, a]; exact Nat.mod_eq_of_lt (by omega)
                rw [hdi] at hlt; omega
              by_cases hia : i = a
              · exact hia ▸ hAa
              · by_contra hniA
                have hBi := (hcov' i).resolve_left hniA
                have h1lta : (⟨1, by omega⟩ : Fin k) < a := by
                  rw [Fin.lt_def, ha_val]
                  dsimp only
                  by_contra hle1
                  have ha1 : a = ⟨1, by omega⟩ := Fin.ext (by rw [ha_val]; dsimp only; omega)
                  exact h1A (ha1 ▸ hAa)
                have halti : a < i := by
                  rw [Fin.lt_def, ha_val]
                  have : i.1 ≠ aVal := fun h ↦ hia (Fin.ext h)
                  omega
                exact hno4' ⟨⟨0, hkpos⟩, ⟨1, by omega⟩, a, i,
                  Fin.lt_def.mpr (by dsimp only; omega), h1lta, halti,
                  Or.inl ⟨h0.1, h1B, hAa, hBi⟩⟩
            · intro i hle
              rw [hda0] at hle
              by_cases hi0 : i.1 = 0
              · exact (Fin.ext hi0 : i = ⟨0, hkpos⟩) ▸ h0.2
              · have hlt_a : i.1 < aVal := by
                  by_contra hge
                  have hdi : cyclicDist k a i = i.1 - aVal := by
                    simp only [cyclicDist, a]
                    rw [show i.1 + k - aVal = (i.1 - aVal) + k by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]
                  rw [hdi] at hle; omega
                by_contra hniB
                have hAi := (hcov' i).resolve_right hniB
                have hle' : aVal ≤ i.1 := Nat.find_min' hexA ⟨i.2, by omega, hAi⟩
                omega
    · -- A ∩ B = ∅: find a B → A transition and rotate it to (k - 1, 0)
      have hdisj : ∀ i, ¬ (A i ∧ B i) := fun i hi ↦ h1 ⟨i, hi⟩
      let nextF : Fin k → Fin k := fun i ↦ ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      have hex_tr : ∃ r : Fin k, B r ∧ A (nextF r) := by
        by_contra hnot
        push Not at hnot
        obtain ⟨b₀, hb₀⟩ := hB
        have hallB : ∀ n : ℕ, B ((nextF^[n]) b₀) := by
          intro n
          induction n with
          | zero => exact hb₀
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            exact (hcov _).resolve_left (hnot _ ih)
        obtain ⟨a₀, ha₀⟩ := hA
        have hit : ∀ n : ℕ, ((nextF^[n]) b₀).1 = (b₀.1 + n) % k := by
          intro n
          induction n with
          | zero => simp [Nat.mod_eq_of_lt b₀.2]
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            simp only [nextF, ih]
            rw [Nat.mod_add_mod, Nat.add_assoc]
        have heq : (nextF^[cyclicDist k b₀ a₀]) b₀ = a₀ := by
          have ha₀_lt := a₀.2
          have hb₀_lt := b₀.2
          apply Fin.ext
          rw [hit]
          simp only [cyclicDist]
          by_cases hle : b₀.1 ≤ a₀.1
          · have h1 : (a₀.1 + k - b₀.1) % k = a₀.1 - b₀.1 := by
              rw [show a₀.1 + k - b₀.1 = (a₀.1 - b₀.1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, show b₀.1 + (a₀.1 - b₀.1) = a₀.1 by omega, Nat.mod_eq_of_lt ha₀_lt]
          · have h1 : (a₀.1 + k - b₀.1) % k = a₀.1 + k - b₀.1 := Nat.mod_eq_of_lt (by omega)
            rw [h1, show b₀.1 + (a₀.1 + k - b₀.1) = a₀.1 + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ha₀_lt]
        exact hdisj a₀ ⟨ha₀, heq ▸ hallB (cyclicDist k b₀ a₀)⟩
      obtain ⟨r, hBr, hAnext⟩ := hex_tr
      apply hlift (nextF r)
      let A' : Fin k → Prop := fun i ↦ A (paRotF (nextF r) i)
      let B' : Fin k → Prop := fun i ↦ B (paRotF (nextF r) i)
      have hcov' : ∀ i, A' i ∨ B' i := fun i ↦ hcov (paRotF (nextF r) i)
      have hno4' := no4_rotFin (nextF r) hno4
      have hA0 : A' ⟨0, hkpos⟩ := by
        have hrot0 : paRotF (nextF r) ⟨0, hkpos⟩ = nextF r := by
          apply Fin.ext; simp [paRotF, Nat.mod_eq_of_lt (nextF r).2]
        simpa [A', hrot0] using hAnext
      have hBlast : B' ⟨k - 1, by omega⟩ := by
        have hrotL : paRotF (nextF r) ⟨k - 1, by omega⟩ = r := by
          apply Fin.ext
          simp only [paRotF, Equiv.coe_fn_mk, nextF]
          by_cases hr : r.1 + 1 < k
          · rw [Nat.mod_eq_of_lt hr, show k - 1 + (r.1 + 1) = r.1 + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
          · have hrk : r.1 + 1 = k := by have := r.2; omega
            rw [hrk, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
            omega
        simpa [B', hrotL] using hBr
      have hexB' : ∃ n : ℕ, ∃ hn : n < k, B' ⟨n, hn⟩ := ⟨k - 1, by omega, hBlast⟩
      set bVal := Nat.find hexB'
      obtain ⟨hb_lt, hBb0⟩ := Nat.find_spec hexB'
      let b : Fin k := ⟨bVal, hb_lt⟩
      have hBb : B' b := hBb0
      have hb_val : b.1 = bVal := rfl
      have hb_ne0 : (⟨0, hkpos⟩ : Fin k) ≠ b := by
        intro h
        exact hdisj _ ⟨hA0, h ▸ hBb⟩
      have hd0 : ∀ i : Fin k, cyclicDist k ⟨0, hkpos⟩ i = i.1 := fun i ↦ by
        simp only [cyclicDist, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      refine ⟨⟨0, hkpos⟩, b, hb_ne0, ?_, ?_, fun i hi ↦ (hdisj _ hi).elim⟩
      · intro i hlt
        rw [hd0, hd0, hb_val] at hlt
        by_contra hniA
        have hle : bVal ≤ i.1 := Nat.find_min' hexB' ⟨i.2, (hcov' i).resolve_left hniA⟩
        omega
      · intro i hle
        rw [hd0, hd0, hb_val] at hle
        by_cases hib : i = b
        · exact hib ▸ hBb
        · by_cases hilast : i = ⟨k - 1, by omega⟩
          · exact hilast ▸ hBlast
          · by_contra hniB
            have hAi := (hcov' i).resolve_right hniB
            have h0ltb : (⟨0, hkpos⟩ : Fin k) < b := by
              rw [Fin.lt_def, hb_val]
              dsimp only
              have : 0 ≠ bVal := fun h ↦ hb_ne0 (Fin.ext h)
              omega
            have hblti : b < i := by
              rw [Fin.lt_def, hb_val]
              have : i.1 ≠ bVal := fun h ↦ hib (Fin.ext h)
              omega
            have hiltL : i < ⟨k - 1, by omega⟩ := by
              rw [Fin.lt_def]
              dsimp only
              have : i.1 ≠ k - 1 := fun h ↦ hilast (Fin.ext h)
              have := i.2; omega
            exact hno4' ⟨⟨0, hkpos⟩, b, i, ⟨k - 1, by omega⟩, h0ltb, hblti, hiltL,
              Or.inl ⟨hA0, hBb, hAi, hBlast⟩⟩

end CyclicArcSplit

end SimpleGraph
