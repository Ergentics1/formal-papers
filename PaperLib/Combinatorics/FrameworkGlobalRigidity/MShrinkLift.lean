module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.MPendantLift

/-!
# Transfer of $3$-$M$-Admissibility Across Triangle-Shrinking Operations

This module generalizes triangle-shrinking transfer (`ShrinkTransfer`) from planar circuits to
spanning $M$-connected graphs (`SimpleGraph.IsMConnected`) for an $M$-pendant `(B, p, q, z, v)`
of a $3$-connected graph `G`:

1. **`isMAdmAt_of_shrinkGraph`** (private): lifts $M$-admissibility from `shrinkGraph G B p q z`
   at any `w ∈ Bᶜ` to `G`, applying `isMConnected_of_shrink_gluing` in both the `w ≠ v` and
   `w = v` cases.
2. **`shrink_threeConn_opp_M`** (private): rules out the splitting case where `p, q` lie on
   opposite sides of a $2$-separation `(A, B₂, a, b)` of `(G.oneReduce w x y)`.
3. **`IsMPendant.isThreeAdmMAt_of_shrinkGraph`** and **`IsMPendant.isThreeAdmM_of_shrinkGraph`**:
   lifts $3$-$M$-admissibility from `shrinkGraph G B p q z` at any `w ∈ Bᶜ` to `G` whenever
   `(G + pq)[B]` is $3$-connected.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

section MShrinkLift

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Private helper: lifts $M$-admissibility from `shrinkGraph G B p q z` at any `w ∈ Bᶜ` back to
`G`, handling both `w ≠ v` and `w = v` via `isMConnected_of_shrink_gluing`. -/
private lemma isMAdmAt_of_shrinkGraph {G : SimpleGraph V}
    {B : Finset V} {p q z v w x y : V} (h : G.IsMPendant B p q z v)
    (hwc : w ∈ Bᶜ) (hxS : x ∈ shrinkSet B p q z) (hyS : y ∈ shrinkSet B p q z)
    (hadm : (shrinkGraph G B p q z).IsMAdmAt
      ⟨w, Finset.mem_union_left _ hwc⟩ ⟨x, hxS⟩ ⟨y, hyS⟩) :
    G.IsMAdmAt w x y := by
  classical
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, hvB, hzv, hHB, hcr⟩ := h
  have hwB : w ∉ B := Finset.mem_compl.mp hwc
  let S : Finset V := shrinkSet B p q z
  let Gt := shrinkGraph G B p q z
  let w' : ↥(S : Set V) := ⟨w, Finset.mem_union_left _ hwc⟩
  let x' : ↥(S : Set V) := ⟨x, hxS⟩
  let y' : ↥(S : Set V) := ⟨y, hyS⟩
  obtain ⟨hdeg_Gt, hGt_wx, hGt_wy, hxy', hGt_nxy, hGt₁_M⟩ := hadm
  rw [natCard_neighborSet_eq_degree] at hdeg_Gt
  have hwx : G.Adj w x := (shrinkGraph_adj_of_mem_compl hpB hqB hzB hwc).mp hGt_wx
  have hwy : G.Adj w y := (shrinkGraph_adj_of_mem_compl hpB hqB hzB hwc).mp hGt_wy
  have hxy : x ≠ y := fun heq ↦ hxy' (Subtype.ext heq)
  -- Since `¬ Gt.Adj x' y'`, `x` and `y` cannot both lie in `B` (as `B ∩ S = {p, q, z}` is a K₃)
  have hnot_both_B : ¬ (x ∈ B ∧ y ∈ B) := by
    rintro ⟨hxB, hyB⟩
    have hx_t : x ∈ ({p, q, z} : Finset V) := by
      rcases mem_shrinkSet.mp hxS with h1 | h1 | h1 | h1
      · exact (h1 hxB).elim
      · simp [h1]
      · simp [h1]
      · simp [h1]
    have hy_t : y ∈ ({p, q, z} : Finset V) := by
      rcases mem_shrinkSet.mp hyS with h1 | h1 | h1 | h1
      · exact (h1 hyB).elim
      · simp [h1]
      · simp [h1]
      · simp [h1]
    exact hGt_nxy (shrinkGraph_adj_of_mem_triple hx_t hy_t hxy')
  have hnxy : ¬ G.Adj x y := fun hGxy ↦ by
    by_cases hxB : x ∈ B
    · have hyc : y ∈ Bᶜ := Finset.mem_compl.mpr fun hyB ↦ hnot_both_B ⟨hxB, hyB⟩
      exact hGt_nxy ((shrinkGraph_adj_of_mem_compl hpB hqB hzB hyc).mpr hGxy.symm).symm
    · have hxc : x ∈ Bᶜ := Finset.mem_compl.mpr hxB
      exact hGt_nxy ((shrinkGraph_adj_of_mem_compl hpB hqB hzB hxc).mpr hGxy)
  have hdeg_w : Nat.card (G.neighborSet w) = 3 := by
    rw [natCard_neighborSet_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    let f : ↥(S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : (Gt.neighborFinset w').map f = G.neighborFinset w := by
      ext u
      simp only [f, Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact (shrinkGraph_adj_of_mem_compl hpB hqB hzB hwc).mp hr
      · intro hwu
        have huS : u ∈ S := by
          by_cases huB : u ∈ B
          · by_cases hup : u = p
            · exact mem_shrinkSet.mpr (Or.inr (Or.inl hup))
            · by_cases huq : u = q
              · exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl huq)))
              · have hu_sd : u ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨huB, by simp [hup, huq]⟩
                exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr
                  (h.eq_zv_of_adj hu_sd hwc hwu.symm).1)))
          · exact mem_shrinkSet.mpr (Or.inl huB)
        exact ⟨⟨u, huS⟩, (shrinkGraph_adj_of_mem_compl hpB hqB hzB hwc).mpr hwu, rfl⟩
    rw [← hmap, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg_Gt
  refine ⟨hdeg_w, hwx, hwy, hxy, hnxy, ?_⟩
  -- Prove `(G.oneReduce w x y).IsMConnected` via `isMConnected_of_shrink_gluing`
  let G₁ := G.oneReduce w x y
  let V₁ := {t : V // t ≠ w}
  let B' : Finset V₁ := Finset.univ.filter fun t ↦ t.1 ∈ B
  have hpw : p ≠ w := fun heq ↦ hwB (heq ▸ hpB)
  have hqw : q ≠ w := fun heq ↦ hwB (heq ▸ hqB)
  have hzw : z ≠ w := fun heq ↦ hwB (heq ▸ hzB)
  let p' : V₁ := ⟨p, hpw⟩
  let q' : V₁ := ⟨q, hqw⟩
  let z' : V₁ := ⟨z, hzw⟩
  have hp'B' : p' ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpB⟩
  have hq'B' : q' ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB⟩
  have hz'B' : z' ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzB⟩
  have hp'q' : p' ≠ q' := fun heq ↦ hpq (congrArg Subtype.val heq)
  have hp'z' : p' ≠ z' := fun heq ↦ hpz (congrArg Subtype.val heq)
  have hq'z' : q' ≠ z' := fun heq ↦ hqz (congrArg Subtype.val heq)
  -- `((G₁ + p'q')[B']) ≃g ((G + pq)[B])` since `¬ (x ∈ B ∧ y ∈ B)`
  have hiso_B : (G₁.addEdge p' q').induce (B' : Set V₁) ≃g
      (G.addEdge p q).induce (B : Set V) :=
    { toFun := fun t ↦ ⟨t.1.1, Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp t.2)).2⟩
      invFun := fun t ↦ ⟨⟨t.1, fun heq ↦ hwB (heq ▸ Finset.mem_coe.mp t.2)⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp t.2⟩)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by
        intro a b
        change (G.addEdge p q).Adj a.1.1 b.1.1 ↔ (G₁.addEdge p' q').Adj a.1 b.1
        rw [addEdge_adj, addEdge_adj, G.oneReduce_adj]
        have haB : a.1.1 ∈ B := (Finset.mem_filter.mp (Finset.mem_coe.mp a.2)).2
        have hbB : b.1.1 ∈ B := (Finset.mem_filter.mp (Finset.mem_coe.mp b.2)).2
        constructor
        · rintro (hG | ⟨hne, hpair⟩)
          · exact Or.inl (Or.inl hG)
          · refine Or.inr ⟨fun heq ↦ hne (congrArg Subtype.val heq), ?_⟩
            rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
        · rintro ((hG | ⟨_, hpair⟩) | ⟨hne, hpair⟩)
          · exact Or.inl hG
          · exfalso; rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hnot_both_B ⟨h1 ▸ haB, h2 ▸ hbB⟩
            · exact hnot_both_B ⟨h2 ▸ hbB, h1 ▸ haB⟩
          · refine Or.inr ⟨fun heq ↦ hne (Subtype.ext heq), ?_⟩
            rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩) }
  have hHB' : ((G₁.addEdge p' q').induce (B' : Set V₁)).IsMConnected :=
    (Iso.isMConnected_iff hiso_B).mpr hHB
  -- `shrinkGraph G₁ B' p' q' z' ≃g Gt.oneReduce w' x' y'` (holds uniformly for all `w ∈ Bᶜ`)
  have hS'_iff : ∀ t : V₁, t ∈ shrinkSet B' p' q' z' ↔ t.1 ∈ S := by
    intro t
    simp only [S, mem_shrinkSet, B', Finset.mem_filter, Finset.mem_univ, true_and, p', q', z']
    constructor
    · rintro (h1 | h1 | h1 | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl (congrArg Subtype.val h1))
      · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h1)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h1)))
    · rintro (h1 | h1 | h1 | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl (Subtype.ext h1))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext h1)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext h1)))
  have hiso_Gt : shrinkGraph G₁ B' p' q' z' ≃g Gt.oneReduce w' x' y' :=
    { toFun := fun t ↦ ⟨⟨t.1.1, (hS'_iff t.1).mp (Finset.mem_coe.mp t.2)⟩,
        fun heq ↦ t.1.2 (congrArg Subtype.val heq)⟩
      invFun := fun u ↦ ⟨⟨u.1.1, fun heq ↦ u.2 (Subtype.ext heq)⟩,
        Finset.mem_coe.mpr ((hS'_iff ⟨u.1.1, fun heq ↦ u.2 (Subtype.ext heq)⟩).mpr
          (Finset.mem_coe.mp u.1.2))⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := by
        intro a b
        change (Gt.oneReduce w' x' y').Adj
            ⟨⟨a.1.1, _⟩, _⟩ ⟨⟨b.1.1, _⟩, _⟩ ↔ (shrinkGraph G₁ B' p' q' z').Adj a b
        by_cases haB : a.1.1 ∈ B
        · by_cases hbB : b.1.1 ∈ B
          · have ha_t : a.1.1 ∈ ({p, q, z} : Finset V) := by
              rcases mem_shrinkSet.mp ((hS'_iff a.1).mp (Finset.mem_coe.mp a.2)) with
                h1 | h1 | h1 | h1
              · exact (h1 haB).elim
              · simp [h1]
              · simp [h1]
              · simp [h1]
            have hb_t : b.1.1 ∈ ({p, q, z} : Finset V) := by
              rcases mem_shrinkSet.mp ((hS'_iff b.1).mp (Finset.mem_coe.mp b.2)) with
                h1 | h1 | h1 | h1
              · exact (h1 hbB).elim
              · simp [h1]
              · simp [h1]
              · simp [h1]
            have ha_t' : a.1 ∈ ({p', q', z'} : Finset V₁) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_t ⊢
              rcases ha_t with h1 | h1 | h1
              · exact Or.inl (Subtype.ext h1)
              · exact Or.inr (Or.inl (Subtype.ext h1))
              · exact Or.inr (Or.inr (Subtype.ext h1))
            have hb_t' : b.1 ∈ ({p', q', z'} : Finset V₁) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb_t ⊢
              rcases hb_t with h1 | h1 | h1
              · exact Or.inl (Subtype.ext h1)
              · exact Or.inr (Or.inl (Subtype.ext h1))
              · exact Or.inr (Or.inr (Subtype.ext h1))
            constructor
            · intro hGt1
              have hne : a ≠ b := fun heq ↦
                hGt1.ne (Subtype.ext (Subtype.ext (congrArg (fun t : ↥(_ : Set V₁) ↦ t.1.1) heq)))
              exact shrinkGraph_adj_of_mem_triple ha_t' hb_t' hne
            · intro hG1s
              have hne : (⟨a.1.1, (hS'_iff a.1).mp (Finset.mem_coe.mp a.2)⟩ : ↥(S : Set V)) ≠
                  ⟨b.1.1, (hS'_iff b.1).mp (Finset.mem_coe.mp b.2)⟩ := fun heq ↦
                hG1s.ne (Subtype.ext (Subtype.ext
                  (congrArg (Subtype.val : ↥(S : Set V) → V) heq)))
              exact (Gt.oneReduce_adj w' x' y' _ _).mpr
                (Or.inl (shrinkGraph_adj_of_mem_triple ha_t hb_t hne))
          · have hbc : b.1.1 ∈ Bᶜ := Finset.mem_compl.mpr hbB
            have hbc' : b.1 ∈ B'ᶜ := Finset.mem_compl.mpr fun h' ↦
              hbB (Finset.mem_filter.mp h').2
            rw [SimpleGraph.adj_comm (Gt.oneReduce _ _ _),
              SimpleGraph.adj_comm (shrinkGraph G₁ _ _ _ _),
              Gt.oneReduce_adj,
              shrinkGraph_adj_of_mem_compl hpB hqB hzB hbc,
              shrinkGraph_adj_of_mem_compl hp'B' hq'B' hz'B' hbc',
              G.oneReduce_adj]
            constructor
            · rintro (hG | ⟨hne, hpair⟩)
              · exact Or.inl hG
              · refine Or.inr ⟨fun heq ↦ hne (Subtype.ext heq), ?_⟩
                rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
                · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
            · rintro (hG | ⟨hne, hpair⟩)
              · exact Or.inl hG
              · refine Or.inr ⟨fun heq ↦ hne (congrArg (Subtype.val : ↥(S : Set V) → V) heq), ?_⟩
                rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
                · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
        · have hac : a.1.1 ∈ Bᶜ := Finset.mem_compl.mpr haB
          have hac' : a.1 ∈ B'ᶜ := Finset.mem_compl.mpr fun h' ↦
            haB (Finset.mem_filter.mp h').2
          rw [Gt.oneReduce_adj,
            shrinkGraph_adj_of_mem_compl hpB hqB hzB hac,
            shrinkGraph_adj_of_mem_compl hp'B' hq'B' hz'B' hac',
            G.oneReduce_adj]
          constructor
          · rintro (hG | ⟨hne, hpair⟩)
            · exact Or.inl hG
            · refine Or.inr ⟨fun heq ↦ hne (Subtype.ext heq), ?_⟩
              rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
          · rintro (hG | ⟨hne, hpair⟩)
            · exact Or.inl hG
            · refine Or.inr ⟨fun heq ↦ hne (congrArg (Subtype.val : ↥(S : Set V) → V) heq), ?_⟩
              rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩) }
  have hGt'_M : (shrinkGraph G₁ B' p' q' z').IsMConnected :=
    (Iso.isMConnected_iff hiso_Gt).mpr hGt₁_M
  by_cases hwv : w = v
  · -- Case `w = v`: must have `x = z ∨ y = z`, otherwise `deg_{Gt₁} z ≤ 2`
    have hxz_or_yz : x = z ∨ y = z := by
      by_contra hneither; push Not at hneither
      let Vt₁ := {r : ↥(S : Set V) // r ≠ w'}
      let p₁ : Vt₁ := ⟨⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩,
        fun heq ↦ hpw (congrArg Subtype.val heq)⟩
      let q₁ : Vt₁ := ⟨⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩,
        fun heq ↦ hqw (congrArg Subtype.val heq)⟩
      let z₁ : Vt₁ := ⟨⟨z, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩,
        fun heq ↦ hzw (congrArg Subtype.val heq)⟩
      have hsub : (Gt.oneReduce w' x' y').neighborFinset z₁ ⊆ {p₁, q₁} := by
        intro r hr
        have hadj := ((Gt.oneReduce w' x' y').mem_neighborFinset z₁ r).mp hr
        rcases (Gt.oneReduce_adj w' x' y' z₁ r).mp hadj with hGt_zr | ⟨_, hpair⟩
        · by_cases hrB : r.1.1 ∈ B
          · rcases mem_shrinkSet.mp (Finset.mem_coe.mp r.1.2) with h1 | h1 | h1 | h1
            · exact (h1 hrB).elim
            · have heq : r = p₁ := Subtype.ext (Subtype.ext h1); simp [heq]
            · have heq : r = q₁ := Subtype.ext (Subtype.ext h1); simp [heq]
            · exact (hGt_zr.ne' (Subtype.ext h1)).elim
          · exfalso
            have hrc : r.1.1 ∈ Bᶜ := Finset.mem_compl.mpr hrB
            have hGzr : G.Adj z r.1.1 :=
              ((shrinkGraph_adj_of_mem_compl hpB hqB hzB hrc).mp hGt_zr.symm).symm
            have hz_sd : z ∈ B \ {p, q} :=
              Finset.mem_sdiff.mpr ⟨hzB, by simp [hpz.symm, hqz.symm]⟩
            have hrv : r.1.1 = v := (h.eq_zv_of_adj hz_sd hrc hGzr).2
            exact r.2 (Subtype.ext (hrv.trans hwv.symm))
        · exfalso; rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hneither.1 (congrArg Subtype.val h1).symm
          · exact hneither.2 (congrArg Subtype.val h1).symm
      have hdeg3 : 3 ≤ (Gt.oneReduce w' x' y').degree z₁ := hGt₁_M.three_le_degree z₁
      have hle2 : (Gt.oneReduce w' x' y').degree z₁ ≤ 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    obtain ⟨u, huB, huw, hs_eq⟩ : ∃ u : V, u ∉ B ∧ u ≠ w ∧ s(x, y) = s(z, u) := by
      rcases hxz_or_yz with rfl | rfl
      · exact ⟨y, fun hyB ↦ hnot_both_B ⟨hzB, hyB⟩, hwy.ne', rfl⟩
      · exact ⟨x, fun hxB ↦ hnot_both_B ⟨hxB, hzB⟩, hwx.ne', Sym2.eq_swap⟩
    let u₁ : V₁ := ⟨u, huw⟩
    have hu₁B' : u₁ ∉ B' := fun h' ↦ huB (Finset.mem_filter.mp h').2
    have hzu₁ : G₁.Adj z' u₁ := (G.oneReduce_adj w x y z' u₁).mpr (Or.inr
      ⟨fun heq ↦ by have hzu : z = u := heq; exact huB (hzu ▸ hzB), hs_eq.symm⟩)
    refine isMConnected_of_shrink_gluing hp'B' hq'B' hz'B' hp'q' hp'z' hq'z' hu₁B' hzu₁
      (fun a ha b hb hadj ↦ ?_) hHB' hGt'_M
    have ha_sd : a.1 ∈ B \ {p, q} := by
      obtain ⟨haB', hapq'⟩ := Finset.mem_sdiff.mp ha
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp haB').2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hapq' ⊢
      exact ⟨fun h1 ↦ hapq'.1 (Subtype.ext h1), fun h1 ↦ hapq'.2 (Subtype.ext h1)⟩
    have hbc : b.1 ∈ Bᶜ := Finset.mem_compl.mpr fun hbB ↦
      Finset.mem_compl.mp hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB⟩)
    rcases (G.oneReduce_adj w x y a b).mp hadj with hG | ⟨_, hpair⟩
    · exact (b.2 ((hcr a.1 ha_sd b.1 hbc hG).2.trans hwv.symm)).elim
    · rw [hs_eq] at hpair
      rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact (huB (h1 ▸ (Finset.mem_sdiff.mp ha_sd).1)).elim
  · -- Case `w ≠ v`: neither `x` nor `y` lies in `B \ {p, q}`, so `(z', v₁)` is still unique
    let v₁ : V₁ := ⟨v, fun heq ↦ hwv heq.symm⟩
    have hv₁B' : v₁ ∉ B' := fun h' ↦ hvB (Finset.mem_filter.mp h').2
    have hzv₁ : G₁.Adj z' v₁ := (G.oneReduce_adj w x y z' v₁).mpr (Or.inl hzv)
    have hx_nsd : x ∉ B \ {p, q} := fun hx_sd ↦ hwv (h.eq_zv_of_adj hx_sd hwc hwx.symm).2
    have hy_nsd : y ∉ B \ {p, q} := fun hy_sd ↦ hwv (h.eq_zv_of_adj hy_sd hwc hwy.symm).2
    refine isMConnected_of_shrink_gluing hp'B' hq'B' hz'B' hp'q' hp'z' hq'z' hv₁B' hzv₁
      (fun a ha b hb hadj ↦ ?_) hHB' hGt'_M
    have ha_sd : a.1 ∈ B \ {p, q} := by
      obtain ⟨haB', hapq'⟩ := Finset.mem_sdiff.mp ha
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp haB').2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hapq' ⊢
      exact ⟨fun h1 ↦ hapq'.1 (Subtype.ext h1), fun h1 ↦ hapq'.2 (Subtype.ext h1)⟩
    have hbc : b.1 ∈ Bᶜ := Finset.mem_compl.mpr fun hbB ↦
      Finset.mem_compl.mp hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB⟩)
    rcases (G.oneReduce_adj w x y a b).mp hadj with hG | ⟨_, hpair⟩
    · obtain ⟨h1, h2⟩ := hcr a.1 ha_sd b.1 hbc hG
      exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exfalso; rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hx_nsd (h1 ▸ ha_sd)
      · exact hy_nsd (h1 ▸ ha_sd)

/-- Private helper for `IsMPendant.isThreeAdmMAt_of_shrinkGraph`: rules out the case where `B`
splits across both sides of `(A, B₂)` with `p₁ ∈ B ∩ (A \ B₂)` and `q₁ ∈ B ∩ (B₂ \ A)`. -/
private lemma shrink_threeConn_opp_M {G : SimpleGraph V}
    {B A B₂ : Finset V} {p q p₁ q₁ z v w x y a b : V}
    (h : G.IsMPendant B p q z v) (hpq₁ : (p₁ = p ∧ q₁ = q) ∨ (p₁ = q ∧ q₁ = p))
    (hwc : w ∈ Bᶜ) (hxS : x ∈ shrinkSet B p q z) (hyS : y ∈ shrinkSet B p q z)
    (hGt₁_3 : ((shrinkGraph G B p q z).oneReduce
      ⟨w, Finset.mem_union_left _ hwc⟩ ⟨x, hxS⟩ ⟨y, hyS⟩).IsVertexConnected 3)
    (hGt₁_M : ((shrinkGraph G B p q z).oneReduce
      ⟨w, Finset.mem_union_left _ hwc⟩ ⟨x, hxS⟩ ⟨y, hyS⟩).IsMConnected)
    (hAB_union : A ∪ B₂ = ({w} : Finset V)ᶜ) (hAB_inter : A ∩ B₂ = {a, b})
    (hwB₂ : w ∉ B₂) (hxA : x ∈ A) (hyA : y ∈ A)
    (hno_cross : ∀ r ∈ A, r ∉ B₂ → ∀ t ∈ B₂, t ∉ A → ¬ (G.addEdge x y).Adj r t)
    (haB : a ∈ B) (hbB : b ∈ B)
    (hp₁L : p₁ ∈ B ∩ (A \ B₂)) (hq₁R : q₁ ∈ B ∩ (B₂ \ A)) :
    False := by
  classical
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, _, _, _, _⟩ := h
  have hwB : w ∉ B := Finset.mem_compl.mp hwc
  let S : Finset V := shrinkSet B p q z
  let w' : ↥(S : Set V) := ⟨w, Finset.mem_union_left _ hwc⟩
  let Gt₁ := (shrinkGraph G B p q z).oneReduce w' ⟨x, hxS⟩ ⟨y, hyS⟩
  let Vt₁ := {r : ↥(S : Set V) // r ≠ w'}
  have hp₁q₁ : p₁ ≠ q₁ := hpq₁.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hpq)
    (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hpq.symm)
  have hp₁z : p₁ ≠ z := hpq₁.elim (fun ⟨h1, _⟩ ↦ h1 ▸ hpz) (fun ⟨h1, _⟩ ↦ h1 ▸ hqz)
  have hq₁z : q₁ ≠ z := hpq₁.elim (fun ⟨_, h2⟩ ↦ h2 ▸ hqz) (fun ⟨_, h2⟩ ↦ h2 ▸ hpz)
  have hp₁S : p₁ ∈ S := by
    rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_shrinkSet.mpr (Or.inr (Or.inl rfl))
    · exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hq₁S : q₁ ∈ S := by
    rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))
    · exact mem_shrinkSet.mpr (Or.inr (Or.inl rfl))
  have hzS : z ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hp₁w : p₁ ≠ w := fun heq ↦ hwB (heq ▸ (Finset.mem_inter.mp hp₁L).1)
  have hq₁w : q₁ ≠ w := fun heq ↦ hwB (heq ▸ (Finset.mem_inter.mp hq₁R).1)
  have hzw : z ≠ w := fun heq ↦ hwB (heq ▸ hzB)
  let p₁' : Vt₁ := ⟨⟨p₁, hp₁S⟩, fun heq ↦ hp₁w (congrArg Subtype.val heq)⟩
  let q₁' : Vt₁ := ⟨⟨q₁, hq₁S⟩, fun heq ↦ hq₁w (congrArg Subtype.val heq)⟩
  let z' : Vt₁ := ⟨⟨z, hzS⟩, fun heq ↦ hzw (congrArg Subtype.val heq)⟩
  have htri_eq : ({p, q, z} : Finset V) = {p₁, q₁, z} := by
    rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  by_cases hD_ne : (B₂ \ B).Nonempty
  · -- Subcase 1: `(B₂ \ B).Nonempty` -> 2-separation `((B₂ \ B) ∪ {q₁, z}, (S \ {w}) \ (B₂ \ B))`
    let D : Finset V := B₂ \ B
    have hD_notA : ∀ r ∈ D, r ∉ A := fun r hrD hrA ↦ by
      have hrB₂ := (Finset.mem_sdiff.mp hrD).1
      have hrB := (Finset.mem_sdiff.mp hrD).2
      have hab' : r ∈ ({a, b} : Finset V) := hAB_inter ▸ Finset.mem_inter.mpr ⟨hrA, hrB₂⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hab'
      rcases hab' with h1 | h1
      · exact hrB (h1 ▸ haB)
      · exact hrB (h1 ▸ hbB)
    have hno_DB : ∀ r ∈ D, ∀ t ∈ B \ B₂, ¬ G.Adj r t := fun r hrD t ht hadj ↦ by
      have htB : t ∈ B := (Finset.mem_sdiff.mp ht).1
      have htB₂ : t ∉ B₂ := (Finset.mem_sdiff.mp ht).2
      have htw : t ≠ w := fun heq ↦ hwB (heq ▸ htB)
      have htcw : t ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (Finset.notMem_singleton.mpr htw)
      have htA : t ∈ A := (Finset.mem_union.mp (hAB_union.symm ▸ htcw)).resolve_right htB₂
      exact hno_cross t htA htB₂ r (Finset.mem_sdiff.mp hrD).1 (hD_notA r hrD)
        ((G.addEdge_adj x y t r).mpr (Or.inl hadj.symm))
    let Sw : Finset V := S.erase w
    let liftS : Finset V → Finset Vt₁ := fun T ↦ Finset.univ.filter fun r ↦ r.1.1 ∈ T
    have hlift_card : ∀ T ⊆ Sw, (liftS T).card = T.card := by
      intro T hT
      let f : Vt₁ ↪ V := ⟨fun r ↦ r.1.1, fun _ _ heq ↦ Subtype.ext (Subtype.ext heq)⟩
      have hmap : (liftS T).map f = T := by
        ext t; simp only [liftS, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro ht
          obtain ⟨htw, htS⟩ := Finset.mem_erase.mp (hT ht)
          exact ⟨⟨⟨t, htS⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩, ht, rfl⟩
      rw [← Finset.card_map f, hmap]
    have hD_sub : D ⊆ Sw := fun r hrD ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hwB₂ (heq ▸ (Finset.mem_sdiff.mp hrD).1),
        mem_shrinkSet.mpr (Or.inl (Finset.mem_sdiff.mp hrD).2)⟩
    have hq₁D : q₁ ∉ D := fun h' ↦ (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp hq₁R).1
    have hzD : z ∉ D := fun h' ↦ (Finset.mem_sdiff.mp h').2 hzB
    have hp₁D : p₁ ∉ D := fun h' ↦ (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp hp₁L).1
    let C₁ : Finset Vt₁ := liftS (D ∪ {q₁, z})
    let C₂ : Finset Vt₁ := liftS (Sw \ D)
    have hC₁_sub : D ∪ {q₁, z} ⊆ Sw := Finset.union_subset hD_sub (by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_erase.mpr ⟨hq₁w, hq₁S⟩
      · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_erase.mpr ⟨hzw, hzS⟩)
    have hsep : IsTwoSep Gt₁ C₁ C₂ q₁' z' := by
      refine ⟨?_, ?_, fun heq ↦ hq₁z (congrArg (fun r : Vt₁ ↦ r.1.1) heq), ?_, ?_, ?_⟩
      · ext r; simp only [C₁, C₂, liftS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, iff_true]
        have hrSw : r.1.1 ∈ Sw := Finset.mem_erase.mpr
          ⟨fun heq ↦ r.2 (Subtype.ext heq), Finset.mem_coe.mp r.1.2⟩
        by_cases hrD : r.1.1 ∈ D
        · exact Or.inl (Or.inl hrD)
        · exact Or.inr ⟨hrSw, hrD⟩
      · ext r; simp only [C₁, C₂, liftS, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hrD | hrq | hrz, _, hrnD⟩
          · exact (hrnD hrD).elim
          · exact Or.inl (Subtype.ext (Subtype.ext hrq))
          · exact Or.inr (Subtype.ext (Subtype.ext hrz))
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), Finset.mem_erase.mpr ⟨hq₁w, hq₁S⟩, hq₁D⟩
          · exact ⟨Or.inr (Or.inr rfl), Finset.mem_erase.mpr ⟨hzw, hzS⟩, hzD⟩
      · rw [hlift_card _ hC₁_sub, Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_right]; intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact hq₁D
          · rw [Finset.mem_singleton.mp ht']; exact hzD), Finset.card_pair hq₁z]
        have hDpos : 0 < D.card := hD_ne.card_pos
        omega
      · rw [hlift_card _ Finset.sdiff_subset]
        have hsub3 : ({p₁, q₁, z} : Finset V) ⊆ Sw \ D := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hp₁w, hp₁S⟩, hp₁D⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hq₁w, hq₁S⟩, hq₁D⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzw, hzS⟩, hzD⟩
        have h3 : ({p₁, q₁, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hq₁z]; simp [hp₁q₁, hp₁z]
        exact h3 ▸ Finset.card_le_card hsub3
      · intro r hr1 hr2 t ht2 ht1 hadj
        simp only [C₁, C₂, liftS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hr1 hr2 ht2 ht1
        have hrD : r.1.1 ∈ D := by
          rcases hr1 with h1 | h1 | h1
          · exact h1
          · exact (hr2 ⟨Finset.mem_erase.mpr ⟨h1.symm ▸ hq₁w, h1.symm ▸ hq₁S⟩,
              h1.symm ▸ hq₁D⟩).elim
          · exact (hr2 ⟨Finset.mem_erase.mpr ⟨h1.symm ▸ hzw, h1.symm ▸ hzS⟩,
              h1.symm ▸ hzD⟩).elim
        have hrA : r.1.1 ∉ A := hD_notA r.1.1 hrD
        have hrc : r.1.1 ∈ Bᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hrD).2
        have hrB₂ : r.1.1 ∈ B₂ := (Finset.mem_sdiff.mp hrD).1
        have htD : t.1.1 ∉ D := ht2.2
        have htq : t.1.1 ≠ q₁ := fun heq ↦ ht1 (Or.inr (Or.inl heq))
        have htz : t.1.1 ≠ z := fun heq ↦ ht1 (Or.inr (Or.inr heq))
        have hGadj : G.Adj r.1.1 t.1.1 := by
          rcases ((shrinkGraph G B p q z).oneReduce_adj w' ⟨x, hxS⟩ ⟨y, hyS⟩ r t).mp hadj with
            h1 | ⟨_, h2⟩
          · exact (shrinkGraph_adj_of_mem_compl hpB hqB hzB hrc).mp h1
          · exfalso; rcases Sym2.eq_iff.mp h2 with ⟨hrx, _⟩ | ⟨hry, _⟩
            · exact hrA (congrArg Subtype.val hrx ▸ hxA)
            · exact hrA (congrArg Subtype.val hry ▸ hyA)
        by_cases htB : t.1.1 ∈ B
        · have htp₁ : t.1.1 = p₁ := by
            have h3 : t.1.1 ∈ ({p₁, q₁, z} : Finset V) := by
              rw [← htri_eq]
              rcases mem_shrinkSet.mp (Finset.mem_coe.mp t.1.2) with h1 | h1 | h1 | h1
              · exact (h1 htB).elim
              · simp [h1]
              · simp [h1]
              · simp [h1]
            simp only [Finset.mem_insert, Finset.mem_singleton] at h3
            rcases h3 with h1 | h1 | h1
            · exact h1
            · exact (htq h1).elim
            · exact (htz h1).elim
          exact hno_DB r.1.1 hrD t.1.1 (Finset.mem_sdiff.mpr
            ⟨htB, htp₁ ▸ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁L).2).2⟩) hGadj
        · have htB₂ : t.1.1 ∉ B₂ := fun htB₂ ↦ htD (Finset.mem_sdiff.mpr ⟨htB₂, htB⟩)
          have htw : t.1.1 ≠ w := fun heq ↦ t.2 (Subtype.ext heq)
          have ht_cw : t.1.1 ∈ ({w} : Finset V)ᶜ :=
            Finset.mem_compl.mpr (Finset.notMem_singleton.mpr htw)
          have htA : t.1.1 ∈ A := (Finset.mem_union.mp (hAB_union.symm ▸ ht_cw)).resolve_right htB₂
          exact hno_cross t.1.1 htA htB₂ r.1.1 hrB₂ hrA
            ((G.addEdge_adj x y t.1.1 r.1.1).mpr (Or.inl hGadj.symm))
    exact hsep.not_isVertexConnected_three hGt₁_3
  · -- Subcase 2: `B₂ ⊆ B` -> `Gt₁.neighborFinset q₁' ⊆ {p₁', z'}`, contradicting `3 ≤ deg`
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hD_ne
    have hsub : Gt₁.neighborFinset q₁' ⊆ {p₁', z'} := by
      intro r hr
      have hadj : Gt₁.Adj q₁' r := (Gt₁.mem_neighborFinset q₁' r).mp hr
      by_cases hrB : r.1.1 ∈ B
      · have h3 : r.1.1 ∈ ({p₁, q₁, z} : Finset V) := by
          rw [← htri_eq]
          rcases mem_shrinkSet.mp (Finset.mem_coe.mp r.1.2) with h1 | h1 | h1 | h1
          · exact (h1 hrB).elim
          · simp [h1]
          · simp [h1]
          · simp [h1]
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with h1 | h1 | h1
        · have heq : r = p₁' := Subtype.ext (Subtype.ext h1); simp [heq]
        · exact (hadj.ne (Subtype.ext (Subtype.ext h1.symm))).elim
        · have heq : r = z' := Subtype.ext (Subtype.ext h1); simp [heq]
      · exfalso
        have hrB₂ : r.1.1 ∉ B₂ := fun hrB₂ ↦ hrB (hD_ne hrB₂)
        have hrw : r.1.1 ≠ w := fun heq ↦ r.2 (Subtype.ext heq)
        have hr_cw : r.1.1 ∈ ({w} : Finset V)ᶜ :=
          Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hrw)
        have hrA : r.1.1 ∈ A := (Finset.mem_union.mp (hAB_union.symm ▸ hr_cw)).resolve_right hrB₂
        have hadd_adj : (G.addEdge x y).Adj r.1.1 q₁ := by
          rcases ((shrinkGraph G B p q z).oneReduce_adj w' ⟨x, hxS⟩ ⟨y, hyS⟩ q₁' r).mp hadj with
            h1 | ⟨hne, h2⟩
          · have hGadj := ((shrinkGraph_adj_of_mem_compl hpB hqB hzB
              (Finset.mem_compl.mpr hrB)).mp h1.symm)
            exact (G.addEdge_adj x y r.1.1 q₁).mpr (Or.inl hGadj)
          · refine (G.addEdge_adj x y r.1.1 q₁).mpr
              (Or.inr ⟨fun heq ↦ hne (Subtype.ext heq.symm), ?_⟩)
            rcases Sym2.eq_iff.mp h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h2', congrArg Subtype.val h1⟩)
            · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h2', congrArg Subtype.val h1⟩)
        exact hno_cross r.1.1 hrA hrB₂ q₁ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).1
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).2 hadd_adj
    have hdeg3 : 3 ≤ Gt₁.degree q₁' := hGt₁_M.three_le_degree q₁'
    have hle2 : Gt₁.degree q₁' ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    omega

/-- Triangle-shrinking transfer for $M$-pendants: if `(B, p, q, z, v)` is an `IsMPendant` of a
$3$-connected graph `G` with `(G + pq)[B]` $3$-connected, then every `w ∈ Bᶜ` that is
$3$-$M$-admissible in `shrinkGraph G B p q z` at `(x, y)` is $3$-$M$-admissible in `G` at
`(x, y)`. -/
theorem IsMPendant.isThreeAdmMAt_of_shrinkGraph {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {B : Finset V} {p q z v w x y : V}
    (h : G.IsMPendant B p q z v)
    (hGB3 : ((G.addEdge p q).induce (B : Set V)).IsVertexConnected 3)
    (hwc : w ∈ Bᶜ) (hxS : x ∈ shrinkSet B p q z) (hyS : y ∈ shrinkSet B p q z)
    (hadm : (shrinkGraph G B p q z).IsThreeAdmMAt
      ⟨w, Finset.mem_union_left _ hwc⟩ ⟨x, hxS⟩ ⟨y, hyS⟩) :
    G.IsThreeAdmMAt w x y := by
  classical
  have hM := isMAdmAt_of_shrinkGraph h hwc hxS hyS hadm.1
  refine ⟨hM, ?_⟩
  by_contra hnot3
  obtain ⟨A, B₂, a, b, u, hAB_union, hAB_inter, hab, _, _, hwA, hwB₂, hxA, hyA, hxy_notB₂,
    hwu, huB₂, huA, _, hno_cross, hda_A, hdb_A, hda_B₂, hdb_B₂⟩ :=
    extract_twoSep_of_oneReduce_M h3 hM hnot3
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, _, _, _, _⟩ := h
  have hwB : w ∉ B := Finset.mem_compl.mp hwc
  let S : Finset V := shrinkSet B p q z
  let w' : ↥(S : Set V) := ⟨w, Finset.mem_union_left _ hwc⟩
  let Gt₁ := (shrinkGraph G B p q z).oneReduce w' ⟨x, hxS⟩ ⟨y, hyS⟩
  have hGt₁_3 : Gt₁.IsVertexConnected 3 := hadm.2
  have hGt₁_M : Gt₁.IsMConnected := hadm.1.2.2.2.2.2
  let Vt₁ := {r : ↥(S : Set V) // r ≠ w'}
  let Sw : Finset V := S.erase w
  let liftS : Finset V → Finset Vt₁ := fun T ↦ Finset.univ.filter fun r ↦ r.1.1 ∈ T
  have hlift_card : ∀ T ⊆ Sw, (liftS T).card = T.card := by
    intro T hT
    let f : Vt₁ ↪ V := ⟨fun r ↦ r.1.1, fun _ _ heq ↦ Subtype.ext (Subtype.ext heq)⟩
    have hmap : (liftS T).map f = T := by
      ext t; simp only [liftS, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro ht
        obtain ⟨htw, htS⟩ := Finset.mem_erase.mp (hT ht)
        exact ⟨⟨⟨t, htS⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩, ht, rfl⟩
    rw [← Finset.card_map f, hmap]
  have huS : u ∈ S := by
    by_cases huB : u ∈ B
    · by_cases hup : u = p
      · exact mem_shrinkSet.mpr (Or.inr (Or.inl hup))
      · by_cases huq : u = q
        · exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl huq)))
        · have hu_sd : u ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨huB, by simp [hup, huq]⟩
          exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr (h.eq_zv_of_adj hu_sd hwc hwu.symm).1)))
    · exact mem_shrinkSet.mpr (Or.inl huB)
  have haAB : a ∈ A ∩ B₂ := hAB_inter.symm ▸ Finset.mem_insert_self a {b}
  have hbAB : b ∈ A ∩ B₂ :=
    hAB_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have haw : a ≠ w := fun heq ↦ hwA (heq ▸ (Finset.mem_inter.mp haAB).1)
  have hbw : b ≠ w := fun heq ↦ hwA (heq ▸ (Finset.mem_inter.mp hbAB).1)
  have hzS : z ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))
  -- Helper: build a 2-separation of `Gt₁` from `(A ∩ S, B₂ ∩ S, a, b)` when `B ⊆ A ∨ B ⊆ B₂`
  have hkill_lift : a ∈ S → b ∈ S → 3 ≤ (A ∩ S).card → 3 ≤ (B₂ ∩ S).card →
      (B ⊆ A ∨ B ⊆ B₂) → False := by
    intro haS hbS hAS3 hBS3 hBside
    let a' : Vt₁ := ⟨⟨a, haS⟩, fun heq ↦ haw (congrArg Subtype.val heq)⟩
    let b' : Vt₁ := ⟨⟨b, hbS⟩, fun heq ↦ hbw (congrArg Subtype.val heq)⟩
    have hAS_sub : A ∩ S ⊆ Sw := fun t ht ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ hwA (heq ▸ (Finset.mem_inter.mp ht).1), (Finset.mem_inter.mp ht).2⟩
    have hBS_sub : B₂ ∩ S ⊆ Sw := fun t ht ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ hwB₂ (heq ▸ (Finset.mem_inter.mp ht).1), (Finset.mem_inter.mp ht).2⟩
    have hsep : IsTwoSep Gt₁ (liftS (A ∩ S)) (liftS (B₂ ∩ S)) a' b' := by
      refine ⟨?_, ?_, fun heq ↦ hab (congrArg (fun r : Vt₁ ↦ r.1.1) heq), ?_, ?_, ?_⟩
      · ext r; simp only [liftS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, iff_true]
        have hrw : r.1.1 ≠ w := fun heq ↦ r.2 (Subtype.ext heq)
        have hrc : r.1.1 ∈ ({w} : Finset V)ᶜ :=
          Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hrw)
        rcases Finset.mem_union.mp (hAB_union.symm ▸ hrc) with hrA | hrB₂
        · exact Or.inl ⟨hrA, Finset.mem_coe.mp r.1.2⟩
        · exact Or.inr ⟨hrB₂, Finset.mem_coe.mp r.1.2⟩
      · ext r; simp only [liftS, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hrA, _⟩, ⟨hrB₂, _⟩⟩
          have hab' : r.1.1 ∈ ({a, b} : Finset V) := hAB_inter ▸ Finset.mem_inter.mpr ⟨hrA, hrB₂⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hab'
          rcases hab' with h1 | h1
          · exact Or.inl (Subtype.ext (Subtype.ext h1))
          · exact Or.inr (Subtype.ext (Subtype.ext h1))
        · rintro (rfl | rfl)
          · exact ⟨⟨(Finset.mem_inter.mp haAB).1, haS⟩, ⟨(Finset.mem_inter.mp haAB).2, haS⟩⟩
          · exact ⟨⟨(Finset.mem_inter.mp hbAB).1, hbS⟩, ⟨(Finset.mem_inter.mp hbAB).2, hbS⟩⟩
      · rw [hlift_card _ hAS_sub]; exact hAS3
      · rw [hlift_card _ hBS_sub]; exact hBS3
      · intro r hrA hrB₂ t htB₂ htA hadj
        simp only [liftS, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter] at hrA hrB₂ htB₂ htA
        have hr_nB₂ : r.1.1 ∉ B₂ := fun h' ↦ hrB₂ ⟨h', hrA.2⟩
        have ht_nA : t.1.1 ∉ A := fun h' ↦ htA ⟨h', htB₂.2⟩
        have hadd_adj : (G.addEdge x y).Adj r.1.1 t.1.1 := by
          rcases ((shrinkGraph G B p q z).oneReduce_adj w' ⟨x, hxS⟩ ⟨y, hyS⟩ r t).mp hadj with
            h1 | ⟨hne, h2⟩
          · have hGadj : G.Adj r.1.1 t.1.1 := by
              rcases hBside with hBA | hBB₂
              · have htc : t.1.1 ∈ Bᶜ := Finset.mem_compl.mpr fun htB ↦ ht_nA (hBA htB)
                exact ((shrinkGraph_adj_of_mem_compl hpB hqB hzB htc).mp h1.symm).symm
              · have hrc : r.1.1 ∈ Bᶜ := Finset.mem_compl.mpr fun hrB ↦ hr_nB₂ (hBB₂ hrB)
                exact (shrinkGraph_adj_of_mem_compl hpB hqB hzB hrc).mp h1
            exact (G.addEdge_adj x y r.1.1 t.1.1).mpr (Or.inl hGadj)
          · refine (G.addEdge_adj x y r.1.1 t.1.1).mpr
              (Or.inr ⟨fun heq ↦ hne (Subtype.ext heq), ?_⟩)
            rcases Sym2.eq_iff.mp h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩)
        exact hno_cross r.1.1 hrA.1 hr_nB₂ t.1.1 htB₂.1 ht_nA hadd_adj
    exact hsep.not_isVertexConnected_three hGt₁_3
  let L : Finset V := B ∩ (A \ B₂)
  let R : Finset V := B ∩ (B₂ \ A)
  by_cases hR_ne : R.Nonempty
  · by_cases hL_ne : L.Nonempty
    · -- Case 3: Both `L` and `R` nonempty
      have hB_cov : ∀ t : ↥(B : Set V), t.1 ∈ L ∨ t.1 ∈ R ∨ t.1 = a ∨ t.1 = b := by
        intro t
        have htw : t.1 ≠ w := fun heq ↦ hwB (heq ▸ Finset.mem_coe.mp t.2)
        have htc : t.1 ∈ ({w} : Finset V)ᶜ :=
          Finset.mem_compl.mpr (Finset.notMem_singleton.mpr htw)
        by_cases htA : t.1 ∈ A
        · by_cases htB₂ : t.1 ∈ B₂
          · have hab' : t.1 ∈ ({a, b} : Finset V) := hAB_inter ▸ Finset.mem_inter.mpr ⟨htA, htB₂⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hab'
            exact Or.inr (Or.inr hab')
          · exact Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_coe.mp t.2,
              Finset.mem_sdiff.mpr ⟨htA, htB₂⟩⟩)
        · have htB₂ : t.1 ∈ B₂ := (Finset.mem_union.mp (hAB_union.symm ▸ htc)).resolve_left htA
          exact Or.inr (Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_coe.mp t.2,
            Finset.mem_sdiff.mpr ⟨htB₂, htA⟩⟩))
      let liftB : Finset V → Finset ↥(B : Set V) := fun T ↦ Finset.univ.filter fun r ↦ r.1 ∈ T
      have hliftB_card : ∀ T ⊆ B, (liftB T).card = T.card := by
        intro T hT
        let f : ↥(B : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hmap : (liftB T).map f = T := by
          ext t; simp only [liftB, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨r, hr, rfl⟩; exact hr
          · intro ht; exact ⟨⟨t, hT ht⟩, ht, rfl⟩
        rw [← Finset.card_map f, hmap]
      have hB2 := h.isVertexConnected_two_induce hGB3
      have hno_LR_G : ∀ r ∈ liftB L, ∀ t ∈ liftB R, ¬ (G.induce (B : Set V)).Adj r t := by
        intro r hrL t htR hadj
        simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and] at hrL htR
        exact hno_cross r.1 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrL).2).1
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrL).2).2 t.1
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp htR).2).1
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp htR).2).2
          ((G.addEdge_adj x y r.1 t.1).mpr (Or.inl hadj))
      have hLB_ne : (liftB L).Nonempty := by
        obtain ⟨t, ht⟩ := hL_ne
        exact ⟨⟨t, (Finset.mem_inter.mp ht).1⟩, by simp [liftB, ht]⟩
      have hRB_ne : (liftB R).Nonempty := by
        obtain ⟨t, ht⟩ := hR_ne
        exact ⟨⟨t, (Finset.mem_inter.mp ht).1⟩, by simp [liftB, ht]⟩
      have hdisj_LRB : Disjoint (liftB L) (liftB R) := by
        rw [Finset.disjoint_left]; intro r hrL hrR
        simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and] at hrL hrR
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrL).2).2
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrR).2).1
      have haB_hbB : a ∈ B ∧ b ∈ B := by
        by_contra hnot
        by_cases haB : a ∈ B
        · have hbB : b ∉ B := fun h' ↦ hnot ⟨haB, h'⟩
          apply not_one_cut_of_isVertexConnected_two hB2 hLB_ne hRB_ne (c := ⟨a, haB⟩)
          · simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun h' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2
              (Finset.mem_inter.mp haAB).2
          · simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun h' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2
              (Finset.mem_inter.mp haAB).1
          · exact hdisj_LRB
          · ext r; simp only [liftB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, iff_true]
            rcases hB_cov r with h1 | h2 | h3' | h4
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · exact Or.inr (Subtype.ext h3')
            · exact (hbB (h4 ▸ Finset.mem_coe.mp r.2)).elim
          · exact hno_LR_G
        · by_cases hbB : b ∈ B
          · apply not_one_cut_of_isVertexConnected_two hB2 hLB_ne hRB_ne (c := ⟨b, hbB⟩)
            · simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and]
              exact fun h' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2
                (Finset.mem_inter.mp hbAB).2
            · simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and]
              exact fun h' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2
                (Finset.mem_inter.mp hbAB).1
            · exact hdisj_LRB
            · ext r; simp only [liftB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_singleton, iff_true]
              rcases hB_cov r with h1 | h2 | h3' | h4
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact (haB (h3' ▸ Finset.mem_coe.mp r.2)).elim
              · exact Or.inr (Subtype.ext h4)
            · exact hno_LR_G
          · apply not_zero_cut_of_isVertexConnected_two hB2 hLB_ne hRB_ne hdisj_LRB
            · ext r; simp only [liftB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, iff_true]
              rcases hB_cov r with h1 | h2 | h3' | h4
              · exact Or.inl h1
              · exact Or.inr h2
              · exact (haB (h3' ▸ Finset.mem_coe.mp r.2)).elim
              · exact (hbB (h4 ▸ Finset.mem_coe.mp r.2)).elim
            · exact hno_LR_G
      obtain ⟨haB, hbB⟩ := haB_hbB
      by_cases hopp : (p ∈ L ∧ q ∈ R) ∨ (q ∈ L ∧ p ∈ R)
      · rcases hopp with ⟨hpL, hqR⟩ | ⟨hqL, hpR⟩
        · exact shrink_threeConn_opp_M h (Or.inl ⟨rfl, rfl⟩) hwc hxS hyS hGt₁_3 hGt₁_M
            hAB_union hAB_inter hwB₂ hxA hyA hno_cross haB hbB hpL hqR
        · exact shrink_threeConn_opp_M h (Or.inr ⟨rfl, rfl⟩) hwc hxS hyS hGt₁_3 hGt₁_M
            hAB_union hAB_inter hwB₂ hxA hyA hno_cross haB hbB hqL hpR
      · push Not at hopp
        have haL : a ∉ L := fun h' ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp haAB).2
        have hbL : b ∉ L := fun h' ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp hbAB).2
        have haR : a ∉ R := fun h' ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp haAB).1
        have hbR : b ∉ R := fun h' ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp hbAB).1
        have hsepB : IsTwoSep ((G.addEdge p q).induce (B : Set V))
            (liftB (L ∪ {a, b})) (liftB (R ∪ {a, b})) ⟨a, haB⟩ ⟨b, hbB⟩ := by
          refine ⟨?_, ?_, fun heq ↦ hab (congrArg Subtype.val heq), ?_, ?_, ?_⟩
          · ext r; simp only [liftB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton, iff_true]
            rcases hB_cov r with h1 | h2 | h3' | h4
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inl (Or.inr (Or.inl h3'))
            · exact Or.inl (Or.inr (Or.inr h4))
          · ext r; simp only [liftB, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hr1, hr2⟩
              rcases hr1 with h1 | h1 | h1
              · rcases hr2 with h2 | h2 | h2
                · exact ((Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
                    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1).elim
                · exact Or.inl (Subtype.ext h2)
                · exact Or.inr (Subtype.ext h2)
              · exact Or.inl (Subtype.ext h1)
              · exact Or.inr (Subtype.ext h1)
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
              · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
          · have hLsubB : L ⊆ B := Finset.inter_subset_left
            rw [hliftB_card _ (Finset.union_subset hLsubB (by
              intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact haB
              · rw [Finset.mem_singleton.mp ht']; exact hbB)), Finset.card_union_of_disjoint (by
              rw [Finset.disjoint_right]; intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact haL
              · rw [Finset.mem_singleton.mp ht']; exact hbL), Finset.card_pair hab]
            have hLpos : 0 < L.card := hL_ne.card_pos; omega
          · have hRsubB : R ⊆ B := Finset.inter_subset_left
            rw [hliftB_card _ (Finset.union_subset hRsubB (by
              intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact haB
              · rw [Finset.mem_singleton.mp ht']; exact hbB)), Finset.card_union_of_disjoint (by
              rw [Finset.disjoint_right]; intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact haR
              · rw [Finset.mem_singleton.mp ht']; exact hbR), Finset.card_pair hab]
            have hRpos : 0 < R.card := hR_ne.card_pos; omega
          · intro r hr1 hr2 t ht2 ht1 hadj
            simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton] at hr1 hr2 ht2 ht1
            have hrL : r.1 ∈ L := hr1.resolve_right (fun h' ↦ hr2 (Or.inr h'))
            have htR : t.1 ∈ R := ht2.resolve_right (fun h' ↦ ht1 (Or.inr h'))
            rcases (G.addEdge_adj p q r.1 t.1).mp hadj with h1 | ⟨_, h2⟩
            · exact hno_LR_G r (by simp [liftB, hrL]) t (by simp [liftB, htR]) h1
            · rcases Sym2.eq_iff.mp h2 with ⟨hrp, htq⟩ | ⟨hrq, htp⟩
              · exact hopp.1 (hrp ▸ hrL) (htq ▸ htR)
              · exact hopp.2 (hrq ▸ hrL) (htp ▸ htR)
        exact hsepB.not_isVertexConnected_three hGB3
    · -- Case 2: `L = ∅`, so `B ⊆ B₂`
      rw [Finset.not_nonempty_iff_eq_empty] at hL_ne
      have hBB₂ : B ⊆ B₂ := fun t htB ↦ by
        by_contra htB₂
        have htw : t ≠ w := fun heq ↦ hwB (heq ▸ htB)
        have htc : t ∈ ({w} : Finset V)ᶜ :=
          Finset.mem_compl.mpr (Finset.notMem_singleton.mpr htw)
        have htA : t ∈ A := (Finset.mem_union.mp (hAB_union.symm ▸ htc)).resolve_right htB₂
        have : t ∈ L := Finset.mem_inter.mpr ⟨htB, Finset.mem_sdiff.mpr ⟨htA, htB₂⟩⟩
        rw [hL_ne] at this; exact Finset.notMem_empty t this
      have hnot_sdiff : ∀ c : V,
          2 ≤ ((A \ B₂).filter fun t ↦ G.Adj c t ∨ (c ≠ t ∧ s(c, t) = s(x, y))).card →
          c ∉ B \ {p, q} := by
        intro c hc2 hc_sd
        let F := (A \ B₂).filter fun t ↦ G.Adj c t ∨ (c ≠ t ∧ s(c, t) = s(x, y))
        change 2 ≤ F.card at hc2
        by_cases hcz : c = z
        · subst hcz
          by_cases hzx : c = x ∨ c = y
          · have hwc_adj : G.Adj w c := by
              rcases hzx with h1 | h1
              · rw [h1]; exact hM.2.1
              · rw [h1]; exact hM.2.2.1
            have hwv : w = v := (h.eq_zv_of_adj hc_sd hwc hwc_adj.symm).2
            have hsub : F ⊆ if c = x then {y} else {x} := by
              intro t ht
              obtain ⟨htAB, h1 | ⟨_, h2⟩⟩ := Finset.mem_filter.mp ht
              · have htc : t ∈ Bᶜ := Finset.mem_compl.mpr fun htB ↦
                  (Finset.mem_sdiff.mp htAB).2 (hBB₂ htB)
                have htv := (h.eq_zv_of_adj hc_sd htc h1).2
                exact (hwA (hwv ▸ htv ▸ (Finset.mem_sdiff.mp htAB).1)).elim
              · rcases Sym2.eq_iff.mp h2 with ⟨hcx, hty⟩ | ⟨hcy, htx⟩
                · simp [hcx, hty]
                · have hcx : c ≠ x := fun h' ↦ hM.2.2.2.1 (h'.symm.trans hcy)
                  simp [hcx, htx]
            have hle1 : F.card ≤ 1 := (Finset.card_le_card hsub).trans (by split_ifs <;> simp)
            omega
          · push Not at hzx
            have hsub : F ⊆ {v} := by
              intro t ht
              obtain ⟨htAB, h1 | ⟨_, h2⟩⟩ := Finset.mem_filter.mp ht
              · have htc : t ∈ Bᶜ := Finset.mem_compl.mpr fun htB ↦
                  (Finset.mem_sdiff.mp htAB).2 (hBB₂ htB)
                exact Finset.mem_singleton.mpr (h.eq_zv_of_adj hc_sd htc h1).2
              · rcases Sym2.eq_iff.mp h2 with ⟨hcx, _⟩ | ⟨hcy, _⟩
                · exact (hzx.1 hcx).elim
                · exact (hzx.2 hcy).elim
            have hle1 : F.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
            omega
        · have hsub : F ⊆ if c = x then {y} else {x} := by
            intro t ht
            obtain ⟨htAB, h1 | ⟨_, h2⟩⟩ := Finset.mem_filter.mp ht
            · have htc : t ∈ Bᶜ := Finset.mem_compl.mpr fun htB ↦
                (Finset.mem_sdiff.mp htAB).2 (hBB₂ htB)
              exact (hcz (h.eq_zv_of_adj hc_sd htc h1).1).elim
            · rcases Sym2.eq_iff.mp h2 with ⟨hcx, hty⟩ | ⟨hcy, htx⟩
              · simp [hcx, hty]
              · have hcx : c ≠ x := fun h' ↦ hM.2.2.2.1 (h'.symm.trans hcy)
                simp [hcx, htx]
          have hle1 : F.card ≤ 1 := (Finset.card_le_card hsub).trans (by split_ifs <;> simp)
          omega
      have ha_nsd := hnot_sdiff a hda_A
      have hb_nsd := hnot_sdiff b hdb_A
      have haS : a ∈ S := by
        by_cases haB : a ∈ B
        · by_contra haS'
          exact ha_nsd (Finset.mem_sdiff.mpr ⟨haB, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h' ↦ haS' (mem_shrinkSet.mpr (Or.inr (Or.inl h'))),
              fun h' ↦ haS' (mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl h'))))⟩⟩)
        · exact mem_shrinkSet.mpr (Or.inl haB)
      have hbS : b ∈ S := by
        by_cases hbB : b ∈ B
        · by_contra hbS'
          exact hb_nsd (Finset.mem_sdiff.mpr ⟨hbB, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h' ↦ hbS' (mem_shrinkSet.mpr (Or.inr (Or.inl h'))),
              fun h' ↦ hbS' (mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl h'))))⟩⟩)
        · exact mem_shrinkSet.mpr (Or.inl hbB)
      have hza : z ≠ a := fun heq ↦ ha_nsd (heq ▸ Finset.mem_sdiff.mpr ⟨hzB, by
        simp [hpz.symm, hqz.symm]⟩)
      have hzb : z ≠ b := fun heq ↦ hb_nsd (heq ▸ Finset.mem_sdiff.mpr ⟨hzB, by
        simp [hpz.symm, hqz.symm]⟩)
      have hBS3 : 3 ≤ (B₂ ∩ S).card := by
        have hsub : ({a, b, z} : Finset V) ⊆ B₂ ∩ S := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haAB).2, haS⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbAB).2, hbS⟩
          · exact Finset.mem_inter.mpr ⟨hBB₂ hzB, hzS⟩
        have h3 : ({a, b, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hzb.symm]; simp [hab, hza.symm]
        exact h3 ▸ Finset.card_le_card hsub
      have hAS3 : 3 ≤ (A ∩ S).card := by
        obtain ⟨c, hcA, hcB₂, hcS⟩ : ∃ c, c ∈ A ∧ c ∉ B₂ ∧ c ∈ S := by
          by_cases hxB₂ : x ∈ B₂
          · exact ⟨y, hyA, fun hyB₂ ↦ hxy_notB₂ ⟨hxB₂, hyB₂⟩, hyS⟩
          · exact ⟨x, hxA, hxB₂, hxS⟩
        have hca : c ≠ a := fun heq ↦ hcB₂ (heq ▸ (Finset.mem_inter.mp haAB).2)
        have hcb : c ≠ b := fun heq ↦ hcB₂ (heq ▸ (Finset.mem_inter.mp hbAB).2)
        have hsub : ({a, b, c} : Finset V) ⊆ A ∩ S := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haAB).1, haS⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbAB).1, hbS⟩
          · exact Finset.mem_inter.mpr ⟨hcA, hcS⟩
        have h3 : ({a, b, c} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hcb.symm]; simp [hab, hca.symm]
        exact h3 ▸ Finset.card_le_card hsub
      exact hkill_lift haS hbS hAS3 hBS3 (Or.inr hBB₂)
  · -- Case 1: `R = ∅`, so `B ⊆ A`
    rw [Finset.not_nonempty_iff_eq_empty] at hR_ne
    have hBA : B ⊆ A := fun t htB ↦ by
      by_contra htA
      have htw : t ≠ w := fun heq ↦ hwB (heq ▸ htB)
      have htc : t ∈ ({w} : Finset V)ᶜ :=
        Finset.mem_compl.mpr (Finset.notMem_singleton.mpr htw)
      have htB₂ : t ∈ B₂ := (Finset.mem_union.mp (hAB_union.symm ▸ htc)).resolve_left htA
      have : t ∈ R := Finset.mem_inter.mpr ⟨htB, Finset.mem_sdiff.mpr ⟨htB₂, htA⟩⟩
      rw [hR_ne] at this; exact Finset.notMem_empty t this
    have hnot_sdiff : ∀ c : V, 2 ≤ (G.neighborFinset c ∩ (B₂ \ A)).card → c ∉ B \ {p, q} := by
      intro c hc2 hc_sd
      have hsub : G.neighborFinset c ∩ (B₂ \ A) ⊆ {v} := by
        intro t ht
        obtain ⟨hnbr, ht_sd⟩ := Finset.mem_inter.mp ht
        have htc : t ∈ Bᶜ := Finset.mem_compl.mpr fun htB ↦
          (Finset.mem_sdiff.mp ht_sd).2 (hBA htB)
        exact Finset.mem_singleton.mpr
          (h.eq_zv_of_adj hc_sd htc ((G.mem_neighborFinset c t).mp hnbr)).2
      have hle1 : (G.neighborFinset c ∩ (B₂ \ A)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      omega
    have ha_nsd := hnot_sdiff a hda_B₂
    have hb_nsd := hnot_sdiff b hdb_B₂
    have haS : a ∈ S := by
      by_cases haB : a ∈ B
      · by_contra haS'
        exact ha_nsd (Finset.mem_sdiff.mpr ⟨haB, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h' ↦ haS' (mem_shrinkSet.mpr (Or.inr (Or.inl h'))),
            fun h' ↦ haS' (mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl h'))))⟩⟩)
      · exact mem_shrinkSet.mpr (Or.inl haB)
    have hbS : b ∈ S := by
      by_cases hbB : b ∈ B
      · by_contra hbS'
        exact hb_nsd (Finset.mem_sdiff.mpr ⟨hbB, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h' ↦ hbS' (mem_shrinkSet.mpr (Or.inr (Or.inl h'))),
            fun h' ↦ hbS' (mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl h'))))⟩⟩)
      · exact mem_shrinkSet.mpr (Or.inl hbB)
    have hza : z ≠ a := fun heq ↦ ha_nsd (heq ▸ Finset.mem_sdiff.mpr ⟨hzB, by
      simp [hpz.symm, hqz.symm]⟩)
    have hzb : z ≠ b := fun heq ↦ hb_nsd (heq ▸ Finset.mem_sdiff.mpr ⟨hzB, by
      simp [hpz.symm, hqz.symm]⟩)
    have hua : u ≠ a := fun heq ↦ huA (heq ▸ (Finset.mem_inter.mp haAB).1)
    have hub : u ≠ b := fun heq ↦ huA (heq ▸ (Finset.mem_inter.mp hbAB).1)
    have hAS3 : 3 ≤ (A ∩ S).card := by
      have hsub : ({a, b, z} : Finset V) ⊆ A ∩ S := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haAB).1, haS⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbAB).1, hbS⟩
        · exact Finset.mem_inter.mpr ⟨hBA hzB, hzS⟩
      have h3 : ({a, b, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hzb.symm]; simp [hab, hza.symm]
      exact h3 ▸ Finset.card_le_card hsub
    have hBS3 : 3 ≤ (B₂ ∩ S).card := by
      have hsub : ({a, b, u} : Finset V) ⊆ B₂ ∩ S := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haAB).2, haS⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbAB).2, hbS⟩
        · exact Finset.mem_inter.mpr ⟨huB₂, huS⟩
      have h3 : ({a, b, u} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hub.symm]; simp [hab, hua.symm]
      exact h3 ▸ Finset.card_le_card hsub
    exact hkill_lift haS hbS hAS3 hBS3 (Or.inl hBA)

/-- Corollary of triangle-shrinking transfer: if `(B, p, q, z, v)` is an `IsMPendant` of a
$3$-connected graph `G` with `(G + pq)[B]` $3$-connected, then every `w ∈ Bᶜ` that is
$3$-$M$-admissible in `shrinkGraph G B p q z` is $3$-$M$-admissible in `G`. -/
theorem IsMPendant.isThreeAdmM_of_shrinkGraph {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {B : Finset V} {p q z v w : V}
    (h : G.IsMPendant B p q z v)
    (hGB3 : ((G.addEdge p q).induce (B : Set V)).IsVertexConnected 3)
    (hwc : w ∈ Bᶜ)
    (hadm : (shrinkGraph G B p q z).IsThreeAdmM ⟨w, Finset.mem_union_left _ hwc⟩) :
    G.IsThreeAdmM w := by
  obtain ⟨x', y', hxy⟩ := hadm
  exact ⟨x'.1, y'.1, h.isThreeAdmMAt_of_shrinkGraph h3 hGB3 hwc x'.2 y'.2 hxy⟩

end MShrinkLift

end SimpleGraph
