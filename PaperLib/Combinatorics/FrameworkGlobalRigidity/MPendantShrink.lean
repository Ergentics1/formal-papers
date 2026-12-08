module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.MPendant

/-!
# Triangle-Shrinking Preservation for $M$-Pendants

This module establishes the preservation of `SimpleGraph.IsMConnected`, $3$-connectivity,
$3$-connectivity after deleting `pq`, and `SimpleGraph.IsMinMConnExcept` across
triangle-shrinking of an `SimpleGraph.IsMPendant`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

variable {V : Type*}

section ShrinkMConn

variable [Fintype V] [DecidableEq V]

/-- For an `IsMPendant` coming from a $2$-separation `(A, B, p, q)` of `G - ab`,
`shrinkGraph G B p q b` is `IsMConnected`. -/
theorem shrinkGraph_isMConnected_of_twoSep_deleteEdge {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (hKM : (G.deleteEdges {s(a, b)}).IsMConnected)
    {A B : Finset V} {p q : V} (hsep : IsTwoSep (G.deleteEdges {s(a, b)}) A B p q)
    (haA : a ∈ A \ {p, q}) (hbB : b ∈ B \ {p, q}) :
    (shrinkGraph G B p q b).IsMConnected := by
  classical
  let K := G.deleteEdges {s(a, b)}
  have hP := isMPendant_of_twoSep_deleteEdge hab hKM hsep haA hbB
  have ⟨_, _, hpB, hqB, hbB', hpq, hpb, hqb, haB, _, _, _⟩ := hP
  have ⟨hKA, _⟩ := hKM.cleave_twoSep hsep
  let S := shrinkSet B p q b
  let Gt := shrinkGraph G B p q b
  let b' : ↥(S : Set V) := ⟨b, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let p' : ↥(S : Set V) := ⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩
  let q' : ↥(S : Set V) := ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let a' : ↥(S : Set V) := ⟨a, mem_shrinkSet.mpr (Or.inl haB)⟩
  have hdeg_b : 3 ≤ Gt.degree b' := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({p', q', a'} : Finset ↥(S : Set V)) ⊆ Gt.neighborFinset b' := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [SimpleGraph.mem_neighborFinset]
      rcases hu with rfl | rfl | rfl
      · exact shrinkGraph_adj_of_mem_triple (by simp [b']) (by simp [p'])
          (fun heq ↦ hpb (congrArg Subtype.val heq).symm)
      · exact shrinkGraph_adj_of_mem_triple (by simp [b']) (by simp [q'])
          (fun heq ↦ hqb (congrArg Subtype.val heq).symm)
      · exact ((shrinkGraph_adj_of_mem_compl hpB hqB hbB' (Finset.mem_compl.mpr haB)).mpr hab).symm
    have hpa : p' ≠ a' := fun h ↦ by
      have h' : p = a := congrArg Subtype.val h
      exact haB (h' ▸ hpB)
    have hqa : q' ≠ a' := fun h ↦ by
      have h' : q = a := congrArg Subtype.val h
      exact haB (h' ▸ hqB)
    have hpq' : p' ≠ q' := fun h ↦ hpq (congrArg Subtype.val h)
    have h3 : ({p', q', a'} : Finset ↥(S : Set V)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hqa]; simp [hpq', hpa]
    exact h3 ▸ Finset.card_le_card hsub
  have hSA : ∀ u : V, (u ∈ S ∧ u ≠ b) ↔ u ∈ A := by
    intro u; simp only [S, mem_shrinkSet]
    constructor
    · rintro ⟨huB | hup | huq | hub', hub⟩
      · exact (Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ u)).resolve_right huB
      · exact hup ▸ (Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self p {q})).1
      · exact huq ▸ (Finset.mem_inter.mp
          (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
      · exact (hub hub').elim
    · intro huA
      have hub : u ≠ b := fun h ↦ (Finset.mem_sdiff.mp hbB).2
        (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨h ▸ huA, hbB'⟩)
      refine ⟨?_, hub⟩
      by_cases huB : u ∈ B
      · have hupq : u ∈ ({p, q} : Finset V) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨huA, huB⟩
        rcases Finset.mem_insert.mp hupq with rfl | hq'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp hq')))
      · exact Or.inl huB
  have hiso : (K.addEdge p q).induce (A : Set V) ≃g Gt.induce {u : ↥(S : Set V) | u ≠ b'} :=
    { toFun := fun x ↦ ⟨⟨x.1, ((hSA x.1).mpr (Finset.mem_coe.mp x.2)).1⟩,
        fun heq ↦ ((hSA x.1).mpr (Finset.mem_coe.mp x.2)).2 (congrArg Subtype.val heq)⟩
      invFun := fun y ↦ ⟨y.1.1, Finset.mem_coe.mpr ((hSA y.1.1).mp
        ⟨Finset.mem_coe.mp y.1.2, fun heq ↦ y.2 (Subtype.ext heq)⟩)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := by
        intro x y
        change Gt.Adj ⟨x.1, _⟩ ⟨y.1, _⟩ ↔ (K.addEdge p q).Adj x.1 y.1
        have hxb : x.1 ≠ b := ((hSA x.1).mpr (Finset.mem_coe.mp x.2)).2
        have hyb : y.1 ≠ b := ((hSA y.1).mpr (Finset.mem_coe.mp y.2)).2
        have hne_ab : s(x.1, y.1) ≠ s(a, b) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hyb h2
          · exact hxb h1
        by_cases hxB : x.1 ∈ B
        · by_cases hyB : y.1 ∈ B
          · have hx_pq : x.1 ∈ ({p, q} : Finset V) :=
              hsep.2.1 ▸ Finset.mem_inter.mpr ⟨Finset.mem_coe.mp x.2, hxB⟩
            have hy_pq : y.1 ∈ ({p, q} : Finset V) :=
              hsep.2.1 ▸ Finset.mem_inter.mpr ⟨Finset.mem_coe.mp y.2, hyB⟩
            constructor
            · intro hGt
              have hxy : x.1 ≠ y.1 := fun h ↦ hGt.ne (Subtype.ext h)
              refine (K.addEdge_adj p q x.1 y.1).mpr (Or.inr ⟨hxy, ?_⟩)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx_pq hy_pq
              rcases hx_pq with hxp | hxq <;> rcases hy_pq with hyp | hyq
              · exact (hxy (hxp.trans hyp.symm)).elim
              · rw [hxp, hyq]
              · rw [hxq, hyp, Sym2.eq_swap]
              · exact (hxy (hxq.trans hyq.symm)).elim
            · intro hK
              exact shrinkGraph_adj_of_mem_triple
                (by simp only [Finset.mem_insert, Finset.mem_singleton] at hx_pq ⊢; tauto)
                (by simp only [Finset.mem_insert, Finset.mem_singleton] at hy_pq ⊢; tauto)
                (fun heq ↦ hK.ne (congrArg (Subtype.val : ↥(S : Set V) → V) heq))
          · have hyc : y.1 ∈ Bᶜ := Finset.mem_compl.mpr hyB
            rw [Gt.adj_comm,
              shrinkGraph_adj_of_mem_compl hpB hqB hbB' hyc, G.adj_comm, addEdge_adj,
              deleteEdges_adj]
            constructor
            · intro hG; exact Or.inl ⟨hG, hne_ab⟩
            · rintro (⟨hG, _⟩ | ⟨_, hpair⟩)
              · exact hG
              · exfalso; rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hyB (h2 ▸ hqB)
                · exact hyB (h2 ▸ hpB)
        · have hxc : x.1 ∈ Bᶜ := Finset.mem_compl.mpr hxB
          rw [shrinkGraph_adj_of_mem_compl hpB hqB hbB' hxc, addEdge_adj, deleteEdges_adj]
          constructor
          · intro hG; exact Or.inl ⟨hG, hne_ab⟩
          · rintro (⟨hG, _⟩ | ⟨_, hpair⟩)
            · exact hG
            · exfalso; rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxB (h1 ▸ hpB)
              · exact hxB (h1 ▸ hqB) }
  exact isMConnected_of_delete_degThree hdeg_b ((Iso.isMConnected_iff hiso).mp hKA)

private lemma shrinkGraph_adj_iff_addEdge_of_not_sdiff {G : SimpleGraph V}
    {B : Finset V} {p q z : V} (hpB : p ∈ B) (hqB : q ∈ B) (hzB : z ∈ B)
    {u w : ↥((shrinkSet B p q z : Finset V) : Set V)}
    (hu : u.1 ∉ B \ {p, q}) (hw : w.1 ∉ B \ {p, q}) :
    (shrinkGraph G B p q z).Adj u w ↔ (G.addEdge p q).Adj u.1 w.1 := by
  by_cases huB : u.1 ∈ B
  · by_cases hwB : w.1 ∈ B
    · have hupq : u.1 = p ∨ u.1 = q := by
        by_contra h'; exact hu (Finset.mem_sdiff.mpr ⟨huB, by simp [h']⟩)
      have hwpq : w.1 = p ∨ w.1 = q := by
        by_contra h'; exact hw (Finset.mem_sdiff.mpr ⟨hwB, by simp [h']⟩)
      constructor
      · intro hGt
        have hne : u.1 ≠ w.1 := fun h' ↦ hGt.ne (Subtype.ext h')
        refine (G.addEdge_adj p q u.1 w.1).mpr (Or.inr ⟨hne, ?_⟩)
        rcases hupq with h1 | h1 <;> rcases hwpq with h2 | h2
        · exact (hne (h1.trans h2.symm)).elim
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
        · exact (hne (h1.trans h2.symm)).elim
      · intro hadd
        have hu_t : u.1 ∈ ({p, q, z} : Finset V) :=
          hupq.elim (fun h1 ↦ by simp [h1]) (fun h1 ↦ by simp [h1])
        have hw_t : w.1 ∈ ({p, q, z} : Finset V) :=
          hwpq.elim (fun h1 ↦ by simp [h1]) (fun h1 ↦ by simp [h1])
        exact shrinkGraph_adj_of_mem_triple hu_t hw_t (fun heq ↦ hadd.ne (congrArg Subtype.val heq))
    · rw [SimpleGraph.adj_comm (shrinkGraph G _ _ _ _),
        shrinkGraph_adj_of_mem_compl hpB hqB hzB (Finset.mem_compl.mpr hwB),
        G.adj_comm, addEdge_adj]
      constructor
      · exact Or.inl
      · rintro (hG | ⟨_, hpair⟩)
        · exact hG
        · exfalso; rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [h2] at hwB; exact hwB hqB
          · rw [h2] at hwB; exact hwB hpB
  · rw [shrinkGraph_adj_of_mem_compl hpB hqB hzB (Finset.mem_compl.mpr huB), addEdge_adj]
    constructor
    · exact Or.inl
    · rintro (hG | ⟨_, hpair⟩)
      · exact hG
      · exfalso; rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1] at huB; exact huB hpB
        · rw [h1] at huB; exact huB hqB

/-- If `(B, p, q, z, v)` is an `IsMPendant` and `(v, x, y)` is $M$-admissible with
`x, y ∉ B \ {p, q}` and `¬ (x ∈ B ∧ y ∈ B)`, then `shrinkGraph G B p q z` is `IsMConnected`. -/
theorem IsMPendant.shrinkGraph_isMConnected_of_isMAdmAt {G : SimpleGraph V}
    {B : Finset V} {p q z v x y : V} (h : G.IsMPendant B p q z v)
    (hadm : G.IsMAdmAt v x y) (hx : x ∉ B \ {p, q}) (hy : y ∉ B \ {p, q})
    (hxyB : ¬ (x ∈ B ∧ y ∈ B)) :
    (shrinkGraph G B p q z).IsMConnected := by
  classical
  have ⟨hB4, hB2, hpB, hqB, hzB, hpq, hpz, hqz, hvB, hzv, _, hcr⟩ := h
  obtain ⟨_, hvx, hvy, hxy, _, hG₁M⟩ := hadm
  let G₁ := G.oneReduce v x y
  let A' : Finset {u : V // u ≠ v} := Finset.univ.filter fun u ↦ u.1 ∉ B \ {p, q}
  let B' : Finset {u : V // u ≠ v} := Finset.univ.filter fun u ↦ u.1 ∈ B
  have hpv : p ≠ v := fun heq ↦ hvB (heq ▸ hpB)
  have hqv : q ≠ v := fun heq ↦ hvB (heq ▸ hqB)
  let p' : {u : V // u ≠ v} := ⟨p, hpv⟩
  let q' : {u : V // u ≠ v} := ⟨q, hqv⟩
  have hsep : IsTwoSep G₁ A' B' p' q' := by
    refine ⟨?_, ?_, fun heq ↦ hpq (congrArg Subtype.val heq), ?_, ?_, ?_⟩
    · ext u; simp only [A', B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, iff_true]; tauto
    · ext u; simp only [A', B', Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hnot, huB⟩
        by_contra hnpq
        rw [not_or] at hnpq
        exact hnot ⟨huB, by
          rw [not_or]
          exact ⟨fun h1 ↦ hnpq.1 (Subtype.ext h1), fun h1 ↦ hnpq.2 (Subtype.ext h1)⟩⟩
      · rintro (rfl | rfl)
        · exact ⟨fun h' ↦ h'.2 (Or.inl rfl), hpB⟩
        · exact ⟨fun h' ↦ h'.2 (Or.inr rfl), hqB⟩
    · let f : {u : V // u ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hA'_map : A'.map f = Bᶜ.erase v ∪ {p, q} := by
        ext u
        simp only [A', f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_compl,
          Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨r, hr, rfl⟩
          by_cases hrB : r.1 ∈ B
          · right
            by_contra hnpq; exact hr ⟨hrB, hnpq⟩
          · exact Or.inl ⟨r.2, hrB⟩
        · rintro (⟨huv, huB⟩ | hup | huq)
          · exact ⟨⟨u, huv⟩, fun h' ↦ huB h'.1, rfl⟩
          · exact ⟨⟨p, hpv⟩, fun h' ↦ h'.2 (Or.inl rfl), hup.symm⟩
          · exact ⟨⟨q, hqv⟩, fun h' ↦ h'.2 (Or.inr rfl), huq.symm⟩
      have hdisj : Disjoint (Bᶜ.erase v) ({p, q} : Finset V) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have huB : u ∉ B := Finset.mem_compl.mp (Finset.mem_erase.mp hu1).2
        rcases Finset.mem_insert.mp hu2 with rfl | h'
        · exact huB hpB
        · exact huB (Finset.mem_singleton.mp h' ▸ hqB)
      have hcardA' : A'.card = (Bᶜ.erase v).card + 2 := by
        rw [← Finset.card_map f, hA'_map, Finset.card_union_of_disjoint hdisj,
          Finset.card_pair hpq]
      have hv_compl : v ∈ Bᶜ := Finset.mem_compl.mpr hvB
      have hBc : Bᶜ.card = Fintype.card V - B.card := Finset.card_compl B
      have herase : (Bᶜ.erase v).card = Bᶜ.card - 1 := Finset.card_erase_of_mem hv_compl
      omega
    · have hB'_card : B'.card = B.card := by
        let f : {u : V // u ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hmap : B'.map f = B := by
          ext u; simp only [B', f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨r, hr, hru⟩ ↦ hru ▸ hr,
            fun hu ↦ ⟨⟨u, fun heq ↦ hvB (heq ▸ hu)⟩, hu, rfl⟩⟩
        rw [← Finset.card_map f, hmap]
      omega
    · intro a haA haB b hbB hbA hadj
      simp only [A', B', Finset.mem_filter, Finset.mem_univ, true_and] at haA haB hbB hbA
      have hb_sd : b.1 ∈ B \ {p, q} := by by_contra h'; exact hbA h'
      rcases (G.oneReduce_adj v x y a b).mp hadj with hG | ⟨_, hpair⟩
      · exact a.2 (hcr b.1 hb_sd a.1 (Finset.mem_compl.mpr haB) hG.symm).2
      · rcases Sym2.eq_iff.mp hpair with ⟨_, hby⟩ | ⟨_, hbx⟩
        · exact hy (hby ▸ hb_sd)
        · exact hx (hbx ▸ hb_sd)
  have hH₁M : ((G₁.addEdge p' q').induce (A' : Set _)).IsMConnected :=
    (hG₁M.cleave_twoSep hsep).1
  -- Pick `r ∈ {p, q}` with `r ∉ {x, y}` (exists since `¬ (x ∈ B ∧ y ∈ B)`)
  obtain ⟨r, hrpq, hrx, hry⟩ : ∃ r : V, (r = p ∨ r = q) ∧ r ≠ x ∧ r ≠ y := by
    by_cases hp_xy : p = x ∨ p = y
    · refine ⟨q, Or.inr rfl, fun hqx ↦ ?_, fun hqy ↦ ?_⟩
      · rcases hp_xy with rfl | rfl
        · exact hpq hqx.symm
        · exact hxyB ⟨hqx ▸ hqB, hpB⟩
      · rcases hp_xy with rfl | rfl
        · exact hxyB ⟨hpB, hqy ▸ hqB⟩
        · exact hpq hqy.symm
    · push Not at hp_xy; exact ⟨p, Or.inl rfl, hp_xy.1, hp_xy.2⟩
  let S := shrinkSet B p q z
  let Gt := shrinkGraph G B p q z
  have hpS : p ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inl rfl))
  have hqS : q ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hzS : z ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hvS : v ∈ S := mem_shrinkSet.mpr (Or.inl hvB)
  have hrS : r ∈ S := hrpq.elim (· ▸ hpS) (· ▸ hqS)
  have hxS : x ∈ S := by
    by_cases hxB : x ∈ B
    · have hx_pq : x ∈ ({p, q} : Finset V) := by
        by_contra h'; exact hx (Finset.mem_sdiff.mpr ⟨hxB, h'⟩)
      rcases Finset.mem_insert.mp hx_pq with rfl | h'
      · exact hpS
      · exact (Finset.mem_singleton.mp h') ▸ hqS
    · exact mem_shrinkSet.mpr (Or.inl hxB)
  have hyS : y ∈ S := by
    by_cases hyB : y ∈ B
    · have hy_pq : y ∈ ({p, q} : Finset V) := by
        by_contra h'; exact hy (Finset.mem_sdiff.mpr ⟨hyB, h'⟩)
      rcases Finset.mem_insert.mp hy_pq with rfl | h'
      · exact hpS
      · exact (Finset.mem_singleton.mp h') ▸ hqS
    · exact mem_shrinkSet.mpr (Or.inl hyB)
  let pS : ↥(S : Set V) := ⟨p, hpS⟩
  let qS : ↥(S : Set V) := ⟨q, hqS⟩
  let zS : ↥(S : Set V) := ⟨z, hzS⟩
  let vS : ↥(S : Set V) := ⟨v, hvS⟩
  let rS : ↥(S : Set V) := ⟨r, hrS⟩
  let xS : ↥(S : Set V) := ⟨x, hxS⟩
  let yS : ↥(S : Set V) := ⟨y, hyS⟩
  have hrz : r ≠ z := hrpq.elim (· ▸ hpz) (· ▸ hqz)
  have hrv : r ≠ v := hrpq.elim (· ▸ hpv) (· ▸ hqv)
  have hxz : x ≠ z := fun h' ↦ hx (h' ▸ Finset.mem_sdiff.mpr ⟨hzB, by simp [hpz.symm, hqz.symm]⟩)
  have hyz : y ≠ z := fun h' ↦ hy (h' ▸ Finset.mem_sdiff.mpr ⟨hzB, by simp [hpz.symm, hqz.symm]⟩)
  have hdeg_z : 3 ≤ Gt.degree zS := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({pS, qS, vS} : Finset ↥(S : Set V)) ⊆ Gt.neighborFinset zS := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [SimpleGraph.mem_neighborFinset]
      rcases hu with rfl | rfl | rfl
      · exact shrinkGraph_adj_of_mem_triple (by simp [zS]) (by simp [pS])
          (fun heq ↦ hpz (congrArg Subtype.val heq).symm)
      · exact shrinkGraph_adj_of_mem_triple (by simp [zS]) (by simp [qS])
          (fun heq ↦ hqz (congrArg Subtype.val heq).symm)
      · exact ((shrinkGraph_adj_of_mem_compl hpB hqB hzB
          (Finset.mem_compl.mpr hvB)).mpr hzv.symm).symm
    have h3 : ({pS, qS, vS} : Finset ↥(S : Set V)).card = 3 := by
      have hpqS : pS ≠ qS := fun h' ↦ hpq (congrArg Subtype.val h')
      have hpvS : pS ≠ vS := fun h' ↦ hpv (congrArg Subtype.val h')
      have hqvS : qS ≠ vS := fun h' ↦ hqv (congrArg Subtype.val h')
      rw [Finset.card_insert_of_notMem, Finset.card_pair hqvS]
      simp [hpqS, hpvS]
    exact h3 ▸ Finset.card_le_card hsub
  have hGt_zv : Gt.Adj zS vS :=
    ((shrinkGraph_adj_of_mem_compl hpB hqB hzB (Finset.mem_compl.mpr hvB)).mpr hzv.symm).symm
  have hGt_zr : Gt.Adj zS rS := shrinkGraph_adj_of_mem_triple (by simp [zS])
    (hrpq.elim (fun h1 ↦ by simp [rS, h1]) (fun h1 ↦ by simp [rS, h1]))
    (fun heq ↦ hrz (congrArg Subtype.val heq).symm)
  let Gt₁ := Gt.oneReduce zS vS rS
  let v₁ : {u : ↥(S : Set V) // u ≠ zS} := ⟨vS, fun h' ↦ hzv.ne.symm (congrArg Subtype.val h')⟩
  let r₁ : {u : ↥(S : Set V) // u ≠ zS} := ⟨rS, fun h' ↦ hrz (congrArg Subtype.val h')⟩
  let x₁ : {u : ↥(S : Set V) // u ≠ zS} := ⟨xS, fun h' ↦ hxz (congrArg Subtype.val h')⟩
  let y₁ : {u : ↥(S : Set V) // u ≠ zS} := ⟨yS, fun h' ↦ hyz (congrArg Subtype.val h')⟩
  have hGt₁_vx : Gt₁.Adj v₁ x₁ := (Gt.oneReduce_adj zS vS rS v₁ x₁).mpr (Or.inl
    ((shrinkGraph_adj_of_mem_compl hpB hqB hzB (Finset.mem_compl.mpr hvB)).mpr hvx))
  have hGt₁_vy : Gt₁.Adj v₁ y₁ := (Gt.oneReduce_adj zS vS rS v₁ y₁).mpr (Or.inl
    ((shrinkGraph_adj_of_mem_compl hpB hqB hzB (Finset.mem_compl.mpr hvB)).mpr hvy))
  have hGt₁_vr : Gt₁.Adj v₁ r₁ := (Gt.oneReduce_adj zS vS rS v₁ r₁).mpr (Or.inr
    ⟨fun h' ↦ hrv (congrArg Subtype.val h').symm, rfl⟩)
  have hdeg_v₁ : 3 ≤ Gt₁.degree v₁ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({x₁, y₁, r₁} : Finset _) ⊆ Gt₁.neighborFinset v₁ := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [SimpleGraph.mem_neighborFinset]
      rcases hu with rfl | rfl | rfl <;> assumption
    have h3 : ({x₁, y₁, r₁} : Finset _).card = 3 := by
      have hxy₁ : x₁ ≠ y₁ := fun h' ↦
        hxy (congrArg (fun t : {u : ↥(S : Set V) // u ≠ zS} ↦ t.1.1) h')
      have hxr₁ : x₁ ≠ r₁ := fun h' ↦
        hrx (congrArg (fun t : {u : ↥(S : Set V) // u ≠ zS} ↦ t.1.1) h').symm
      have hyr₁ : y₁ ≠ r₁ := fun h' ↦
        hry (congrArg (fun t : {u : ↥(S : Set V) // u ≠ zS} ↦ t.1.1) h').symm
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyr₁]
      simp [hxy₁, hxr₁]
    exact h3 ▸ Finset.card_le_card hsub
  have hSA' : ∀ u : V, (u ∈ S ∧ u ≠ z ∧ u ≠ v) ↔ (u ≠ v ∧ u ∉ B \ {p, q}) := by
    intro u; simp only [S, mem_shrinkSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨huB | rfl | rfl | rfl, huz, huv⟩
      · exact ⟨huv, fun ⟨h1, _⟩ ↦ huB h1⟩
      · exact ⟨huv, fun ⟨_, h2⟩ ↦ h2 (Or.inl rfl)⟩
      · exact ⟨huv, fun ⟨_, h2⟩ ↦ h2 (Or.inr rfl)⟩
      · exact (huz rfl).elim
    · rintro ⟨huv, hnot⟩
      refine ⟨?_, fun huz ↦ hnot ⟨huz ▸ hzB, by simp [huz, hpz.symm, hqz.symm]⟩, huv⟩
      by_cases huB : u ∈ B
      · by_cases hup : u = p
        · exact Or.inr (Or.inl hup)
        · by_cases huq : u = q
          · exact Or.inr (Or.inr (Or.inl huq))
          · exact (hnot ⟨huB, by simp [hup, huq]⟩).elim
      · exact Or.inl huB
  have hiso : (G₁.addEdge p' q').induce (A' : Set _) ≃g Gt₁.oneReduce v₁ x₁ y₁ :=
    { toFun := fun a ↦
        have h1 := (hSA' a.1.1).mpr ⟨a.1.2, (Finset.mem_filter.mp (Finset.mem_coe.mp a.2)).2⟩
        ⟨⟨⟨a.1.1, h1.1⟩, fun heq ↦ h1.2.1 (congrArg Subtype.val heq)⟩,
          fun heq ↦ h1.2.2 (congrArg (fun t : {u : ↥(S : Set V) // u ≠ zS} ↦ t.1.1) heq)⟩
      invFun := fun b ↦
        have h1 := (hSA' b.1.1.1).mp ⟨Finset.mem_coe.mp b.1.1.2,
          fun heq ↦ b.1.2 (Subtype.ext heq), fun heq ↦ b.2 (Subtype.ext (Subtype.ext heq))⟩
        ⟨⟨b.1.1.1, h1.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
      map_rel_iff' := by
        intro a b
        change (Gt₁.oneReduce v₁ x₁ y₁).Adj _ _ ↔ (G₁.addEdge p' q').Adj a.1 b.1
        have hav : a.1.1 ≠ v := a.1.2
        have hbv : b.1.1 ≠ v := b.1.2
        have haA : a.1.1 ∉ B \ {p, q} := (Finset.mem_filter.mp (Finset.mem_coe.mp a.2)).2
        have hbA : b.1.1 ∉ B \ {p, q} := (Finset.mem_filter.mp (Finset.mem_coe.mp b.2)).2
        have hnot_vr : s((⟨a.1.1, ((hSA' a.1.1).mpr ⟨hav, haA⟩).1⟩ : ↥(S : Set V)),
            ⟨b.1.1, ((hSA' b.1.1).mpr ⟨hbv, hbA⟩).1⟩) ≠ s(vS, rS) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hav (congrArg Subtype.val h1)
          · exact hbv (congrArg Subtype.val h2)
        have hGt_iff : Gt.Adj ⟨a.1.1, ((hSA' a.1.1).mpr ⟨hav, haA⟩).1⟩
            ⟨b.1.1, ((hSA' b.1.1).mpr ⟨hbv, hbA⟩).1⟩ ↔ (G.addEdge p q).Adj a.1.1 b.1.1 :=
          shrinkGraph_adj_iff_addEdge_of_not_sdiff hpB hqB hzB haA hbA
        dsimp only [Equiv.coe_fn_mk]
        simp only [oneReduce_adj, Gt₁, G₁, addEdge_adj]
        rw [hGt_iff, addEdge_adj]
        constructor
        · rintro (((hG | ⟨hne, hpq'⟩) | ⟨_, hvr⟩) | ⟨hne, hxy'⟩)
          · exact Or.inl (Or.inl hG)
          · refine Or.inr ⟨fun heq ↦ hne (congrArg Subtype.val heq), ?_⟩
            rcases Sym2.eq_iff.mp hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
          · exact (hnot_vr hvr).elim
          · refine Or.inl (Or.inr ⟨fun heq ↦ hne (Subtype.ext (Subtype.ext heq)), ?_⟩)
            rcases Sym2.eq_iff.mp hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg (fun t : {u : ↥(S : Set V) // u ≠ zS} ↦
                t.1.1) h1, congrArg (fun t : {u : ↥(S : Set V) // u ≠ zS} ↦ t.1.1) h2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg (fun t : {u : ↥(S : Set V) // u ≠ zS} ↦
                t.1.1) h1, congrArg (fun t : {u : ↥(S : Set V) // u ≠ zS} ↦ t.1.1) h2⟩)
        · rintro ((hG | ⟨hne, hxy'⟩) | ⟨hne, hpq'⟩)
          · exact Or.inl (Or.inl (Or.inl hG))
          · refine Or.inr ⟨fun heq ↦ hne (congrArg (fun t : {u : ↥(S : Set V) // u ≠ zS} ↦
              t.1.1) heq), ?_⟩
            rcases Sym2.eq_iff.mp hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (Subtype.ext h1),
                Subtype.ext (Subtype.ext h2)⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (Subtype.ext h1),
                Subtype.ext (Subtype.ext h2)⟩)
          · refine Or.inl (Or.inl (Or.inr ⟨fun heq ↦ hne (Subtype.ext heq), ?_⟩))
            rcases Sym2.eq_iff.mp hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩) }
  have hGt₁_red : (Gt₁.oneReduce v₁ x₁ y₁).IsMConnected := (Iso.isMConnected_iff hiso).mp hH₁M
  have hGt₁_M : Gt₁.IsMConnected := isMConnected_of_oneReduce hdeg_v₁ hGt₁_vx hGt₁_vy
    (fun heq ↦ hxy (congrArg (fun t : {u : ↥(S : Set V) // u ≠ zS} ↦ t.1.1) heq)) hGt₁_red
  exact isMConnected_of_oneReduce hdeg_z hGt_zv hGt_zr
    (fun heq ↦ hrv (congrArg Subtype.val heq).symm) hGt₁_M

/-- In `shrinkGraph G B p q z`, every neighbor of `z'` lies in `{p', q', v'}`. -/
private lemma shrinkGraph_z_adj_mem_triple {G : SimpleGraph V} {B : Finset V} {p q z v : V}
    (h : G.IsMPendant B p q z v)
    {u : ↥((shrinkSet B p q z : Finset V) : Set V)}
    (hadj : (shrinkGraph G B p q z).Adj
      ⟨z, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩ u) :
    u ∈ ({⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩,
          ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩,
          ⟨v, mem_shrinkSet.mpr (Or.inl h.2.2.2.2.2.2.2.2.1)⟩} :
      Finset ↥((shrinkSet B p q z : Finset V) : Set V)) := by
  have ⟨_, _, hpB, hqB, hzB, _, hpz, hqz, hvB, _, _, _⟩ := h
  let p' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩
  let q' : ↥((shrinkSet B p q z : Finset V) : Set V) :=
    ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let v' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨v, mem_shrinkSet.mpr (Or.inl hvB)⟩
  by_cases hup : u = p'
  · simp [hup, p']
  · by_cases huq : u = q'
    · simp [huq, q']
    · have huc : u.1 ∈ Bᶜ := by
        rcases mem_shrinkSet.mp (Finset.mem_coe.mp u.2) with h1 | h1 | h1 | h1
        · exact Finset.mem_compl.mpr h1
        · exact (hup (Subtype.ext h1)).elim
        · exact (huq (Subtype.ext h1)).elim
        · exact (hadj.ne' (Subtype.ext h1)).elim
      have hGzu : G.Adj z u.1 :=
        ((shrinkGraph_adj_of_mem_compl hpB hqB hzB huc).mp hadj.symm).symm
      have hz_sd : z ∈ B \ {p, q} :=
        Finset.mem_sdiff.mpr ⟨hzB, by simp [hpz.symm, hqz.symm]⟩
      have huv : u = v' := Subtype.ext (h.eq_zv_of_adj hz_sd huc hGzu).2
      simp [huv, v']

/-- The triangle-shrunken graph of an `IsMPendant` in a $3$-connected graph is $3$-connected
whenever it is `IsMConnected`. -/
theorem IsMPendant.shrinkGraph_isVertexConnected_three {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {B : Finset V} {p q z v : V}
    (h : G.IsMPendant B p q z v) (hGt : (shrinkGraph G B p q z).IsMConnected) :
    (shrinkGraph G B p q z).IsVertexConnected 3 := by
  classical
  have ⟨hB4, _, hpB, hqB, hzB, hpq, hpz, hqz, hvB, _, _, _⟩ := h
  have h5 := h.shrinkGraph_card.1
  by_contra hnot3
  obtain ⟨A₀', B₀', a₀', b₀', hsep₀⟩ :=
    exists_isTwoSep_of_not_isVertexConnected_three (by omega) hGt.isVertexConnected_two hnot3
  let p' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩
  let q' : ↥((shrinkSet B p q z : Finset V) : Set V) :=
    ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let z' : ↥((shrinkSet B p q z : Finset V) : Set V) :=
    ⟨z, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hpq' : (shrinkGraph G B p q z).Adj p' q' :=
    shrinkGraph_adj_of_mem_triple (by simp [p']) (by simp [q'])
      (fun heq ↦ hpq (congrArg Subtype.val heq))
  have hpz' : (shrinkGraph G B p q z).Adj p' z' :=
    shrinkGraph_adj_of_mem_triple (by simp [p']) (by simp [z'])
      (fun heq ↦ hpz (congrArg Subtype.val heq))
  have hqz' : (shrinkGraph G B p q z).Adj q' z' :=
    shrinkGraph_adj_of_mem_triple (by simp [q']) (by simp [z'])
      (fun heq ↦ hqz (congrArg Subtype.val heq))
  have htri : (p' ∈ A₀' ∧ q' ∈ A₀' ∧ z' ∈ A₀') ∨ (p' ∈ B₀' ∧ q' ∈ B₀' ∧ z' ∈ B₀') := by
    have hno := hsep₀.2.2.2.2.2
    have hm : ∀ u : ↥((shrinkSet B p q z : Finset V) : Set V), u ∈ A₀' ∨ u ∈ B₀' := fun u ↦
      Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ u)
    by_cases hpA : p' ∈ A₀' <;> by_cases hqA : q' ∈ A₀' <;> by_cases hzA : z' ∈ A₀'
    · exact Or.inl ⟨hpA, hqA, hzA⟩
    · have hzB' := (hm z').resolve_left hzA
      exact Or.inr ⟨by by_contra h'; exact hno p' hpA h' z' hzB' hzA hpz',
        by by_contra h'; exact hno q' hqA h' z' hzB' hzA hqz', hzB'⟩
    · have hqB' := (hm q').resolve_left hqA
      exact Or.inr ⟨by by_contra h'; exact hno p' hpA h' q' hqB' hqA hpq',
        hqB', by by_contra h'; exact hno z' hzA h' q' hqB' hqA hqz'.symm⟩
    · have hqB' := (hm q').resolve_left hqA
      exact Or.inr ⟨by by_contra h'; exact hno p' hpA h' q' hqB' hqA hpq',
        hqB', (hm z').resolve_left hzA⟩
    · have hpB' := (hm p').resolve_left hpA
      exact Or.inr ⟨hpB', by by_contra h'; exact hno q' hqA h' p' hpB' hpA hpq'.symm,
        by by_contra h'; exact hno z' hzA h' p' hpB' hpA hpz'.symm⟩
    · have hpB' := (hm p').resolve_left hpA
      exact Or.inr ⟨hpB', by by_contra h'; exact hno q' hqA h' p' hpB' hpA hpq'.symm,
        (hm z').resolve_left hzA⟩
    · have hpB' := (hm p').resolve_left hpA
      exact Or.inr ⟨hpB', (hm q').resolve_left hqA,
        by by_contra h'; exact hno z' hzA h' p' hpB' hpA hpz'.symm⟩
    · exact Or.inr ⟨(hm p').resolve_left hpA, (hm q').resolve_left hqA, (hm z').resolve_left hzA⟩
  obtain ⟨A', B', a', b', hsep, hpB', hqB', hzB'⟩ :
      ∃ A' B' : Finset ↥((shrinkSet B p q z : Finset V) : Set V),
      ∃ a' b' : ↥((shrinkSet B p q z : Finset V) : Set V),
        IsTwoSep (shrinkGraph G B p q z) A' B' a' b' ∧ p' ∈ B' ∧ q' ∈ B' ∧ z' ∈ B' := by
    rcases htri with ⟨h1, h2, h3'⟩ | ⟨h1, h2, h3'⟩
    · exact ⟨B₀', A₀', a₀', b₀', hsep₀.symm, h1, h2, h3'⟩
    · exact ⟨A₀', B₀', a₀', b₀', hsep₀, h1, h2, h3'⟩
  have hdeg_z : (shrinkGraph G B p q z).degree z' ≤ 3 := by
    let v' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨v, mem_shrinkSet.mpr (Or.inl hvB)⟩
    have hsub : (shrinkGraph G B p q z).neighborFinset z' ⊆ {p', q', v'} := fun u hu ↦
      shrinkGraph_z_adj_mem_triple h ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (by
      calc ({p', q', v'} : Finset _).card ≤ ({q', v'} : Finset _).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({v'} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp)
  have ⟨hda, hdb⟩ := hGt.four_le_degree_of_isTwoSep hsep
  have hza' : z' ≠ a' := fun heq ↦ by rw [heq] at hdeg_z; omega
  have hzb' : z' ≠ b' := fun heq ↦ by rw [heq] at hdeg_z; omega
  let AV : Finset V := A'.map ⟨Subtype.val, Subtype.val_injective⟩
  let BV : Finset V := B'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ B
  have hGsep : IsTwoSep G AV BV a'.1 b'.1 := by
    refine ⟨?_, ?_, fun heq ↦ hsep.2.2.1 (Subtype.ext heq), ?_, ?_, ?_⟩
    · ext u; simp only [AV, BV, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        Finset.mem_univ, iff_true]
      by_cases huB : u ∈ B
      · exact Or.inr (Or.inr huB)
      · let u' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨u, mem_shrinkSet.mpr (Or.inl huB)⟩
        rcases Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ u') with hA | hB'
        · exact Or.inl ⟨u', hA, rfl⟩
        · exact Or.inr (Or.inl ⟨u', hB', rfl⟩)
    · ext u; simp only [AV, BV, Finset.mem_inter, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, hxA, rfl⟩, ⟨y, hyB, hyx⟩ | hxB⟩
        · have hmem : x ∈ ({a', b'} : Finset _) :=
            hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hxA, (Subtype.ext hyx.symm : x = y) ▸ hyB⟩
          rcases Finset.mem_insert.mp hmem with rfl | hb
          · exact Or.inl rfl
          · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp hb))
        · have hxB' : x ∈ B' := by
            rcases mem_shrinkSet.mp (Finset.mem_coe.mp x.2) with h1 | h1 | h1 | h1
            · exact (h1 hxB).elim
            · exact (Subtype.ext h1 : x = p') ▸ hpB'
            · exact (Subtype.ext h1 : x = q') ▸ hqB'
            · exact (Subtype.ext h1 : x = z') ▸ hzB'
          have hmem : x ∈ ({a', b'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hxA, hxB'⟩
          rcases Finset.mem_insert.mp hmem with rfl | hb
          · exact Or.inl rfl
          · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp hb))
      · rintro (rfl | rfl)
        · have ha := Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self a' {b'})
          exact ⟨⟨a', ha.1, rfl⟩, Or.inl ⟨a', ha.2, rfl⟩⟩
        · have hb := Finset.mem_inter.mp
            (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))
          exact ⟨⟨b', hb.1, rfl⟩, Or.inl ⟨b', hb.2, rfl⟩⟩
    · rw [Finset.card_map]; exact hsep.2.2.2.1
    · have hle : B.card ≤ BV.card := Finset.card_le_card Finset.subset_union_right; omega
    · intro u huAV huBV w hwBV hwAV hadj
      obtain ⟨u', hu'A, rfl⟩ := Finset.mem_map.mp huAV
      have hu'B : u' ∉ B' := fun h' ↦
        huBV (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u', h', rfl⟩))
      have hu_compl : u'.1 ∈ Bᶜ := Finset.mem_compl.mpr fun h' ↦
        huBV (Finset.mem_union_right _ h')
      rcases Finset.mem_union.mp hwBV with hwB' | hwB
      · obtain ⟨w', hw'B, rfl⟩ := Finset.mem_map.mp hwB'
        exact hsep.2.2.2.2.2 u' hu'A hu'B w' hw'B (fun h' ↦ hwAV (Finset.mem_map.mpr ⟨w', h', rfl⟩))
          ((shrinkGraph_adj_of_mem_compl hpB hqB hzB hu_compl).mpr hadj)
      · by_cases hw_tri : w ∈ ({p, q, z} : Finset V)
        · let w' : ↥((shrinkSet B p q z : Finset V) : Set V) :=
            ⟨w, Finset.mem_union_right _ hw_tri⟩
          have hw'B : w' ∈ B' := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_tri
            rcases hw_tri with h1 | h1 | h1
            · exact (Subtype.ext h1 : w' = p') ▸ hpB'
            · exact (Subtype.ext h1 : w' = q') ▸ hqB'
            · exact (Subtype.ext h1 : w' = z') ▸ hzB'
          exact hsep.2.2.2.2.2 u' hu'A hu'B w' hw'B
            (fun h' ↦ hwAV (Finset.mem_map.mpr ⟨w', h', rfl⟩))
            ((shrinkGraph_adj_of_mem_compl hpB hqB hzB hu_compl).mpr hadj)
        · have hw_sd : w ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨hwB, fun h' ↦ hw_tri (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h' ⊢; tauto)⟩
          have hwz := (h.eq_zv_of_adj hw_sd hu_compl hadj.symm).1
          exact hw_tri (by simp [hwz])
  exact hGsep.not_isVertexConnected_three h3

/-- If `Gt = shrinkGraph G B p q z` is $3$-connected and `Gt - pq` is `IsMConnected`, then
`Gt - pq` is also $3$-connected. -/
theorem IsMPendant.shrinkGraph_deleteEdges_pq_isVertexConnected_three {G : SimpleGraph V}
    {B : Finset V} {p q z v : V} (h : G.IsMPendant B p q z v)
    (hGt3 : (shrinkGraph G B p q z).IsVertexConnected 3)
    (hKM : ((shrinkGraph G B p q z).deleteEdges
      {s(⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩,
        ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩)}).IsMConnected) :
    ((shrinkGraph G B p q z).deleteEdges
      {s(⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩,
        ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩)}).IsVertexConnected 3 := by
  classical
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, hvB, _, _, _⟩ := h
  let S := shrinkSet B p q z
  let Gt := shrinkGraph G B p q z
  let p' : ↥(S : Set V) := ⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩
  let q' : ↥(S : Set V) := ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let z' : ↥(S : Set V) := ⟨z, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let v' : ↥(S : Set V) := ⟨v, mem_shrinkSet.mpr (Or.inl hvB)⟩
  let K := Gt.deleteEdges {s(p', q')}
  by_contra hnot3
  obtain ⟨L, R, r, s, hsep⟩ :=
    exists_isTwoSep_of_not_isVertexConnected_three hKM.four_le_card hKM.isVertexConnected_two hnot3
  -- `K.degree z' ≤ 3`, so `z' ∉ {r, s}` by `four_le_degree_of_isTwoSep`
  have hdeg_z : K.degree z' ≤ 3 := by
    have hsub : K.neighborFinset z' ⊆ {p', q', v'} := fun u hu ↦
      shrinkGraph_z_adj_mem_triple h (Gt.deleteEdges_le _ ((K.mem_neighborFinset z' u).mp hu))
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (by
      calc ({p', q', v'} : Finset _).card ≤ ({q', v'} : Finset _).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({v'} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp)
  have ⟨hdr, hds⟩ := hKM.four_le_degree_of_isTwoSep hsep
  change 4 ≤ K.degree r at hdr
  change 4 ≤ K.degree s at hds
  have hzr : z' ≠ r := fun heq ↦ by rw [heq] at hdeg_z; omega
  have hzs : z' ≠ s := fun heq ↦ by rw [heq] at hdeg_z; omega
  have hpzK : K.Adj p' z' := deleteEdges_adj.mpr
    ⟨shrinkGraph_adj_of_mem_triple (by simp [p']) (by simp [z'])
      (fun heq ↦ hpz (congrArg Subtype.val heq)), fun heq ↦ by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hqz (congrArg Subtype.val h2).symm
        · exact hpq (congrArg Subtype.val h1)⟩
  have hqzK : K.Adj q' z' := deleteEdges_adj.mpr
    ⟨shrinkGraph_adj_of_mem_triple (by simp [q']) (by simp [z'])
      (fun heq ↦ hqz (congrArg Subtype.val heq)), fun heq ↦ by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hpq (congrArg Subtype.val h1).symm
        · exact hpz (congrArg Subtype.val h2).symm⟩
  -- Since `Gt` is 3-connected, `(L, R, r, s)` fails to be a 2-sep of `Gt`, so `p', q'` cross
  have hcross : (p' ∈ L ∧ p' ∉ R ∧ q' ∈ R ∧ q' ∉ L) ∨ (q' ∈ L ∧ q' ∉ R ∧ p' ∈ R ∧ p' ∉ L) := by
    by_contra hnot
    have hGtsep : IsTwoSep Gt L R r s := by
      refine ⟨hsep.1, hsep.2.1, hsep.2.2.1, hsep.2.2.2.1, hsep.2.2.2.2.1,
        fun u huL huR w hwR hwL hadj ↦ ?_⟩
      by_cases heq : s(u, w) = s(p', q')
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot (Or.inl ⟨huL, huR, hwR, hwL⟩)
        · exact hnot (Or.inr ⟨huL, huR, hwR, hwL⟩)
      · exact hsep.2.2.2.2.2 u huL huR w hwR hwL (deleteEdges_adj.mpr ⟨hadj, heq⟩)
    exact hGtsep.not_isVertexConnected_three hGt3
  have hz_not_both : ¬ (z' ∈ L ∧ z' ∈ R) := fun ⟨h1, h2⟩ ↦ by
    have hmem : z' ∈ ({r, s} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨h1, h2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.elim hzr hzs
  rcases Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ z') with hzL | hzR
  · have hzR' : z' ∉ R := fun h' ↦ hz_not_both ⟨hzL, h'⟩
    rcases hcross with ⟨_, _, hqR, hqL⟩ | ⟨_, _, hpR, hpL⟩
    · exact hsep.2.2.2.2.2 z' hzL hzR' q' hqR hqL hqzK.symm
    · exact hsep.2.2.2.2.2 z' hzL hzR' p' hpR hpL hpzK.symm
  · have hzL' : z' ∉ L := fun h' ↦ hz_not_both ⟨h', hzR⟩
    rcases hcross with ⟨hpL, hpR, _, _⟩ | ⟨hqL, hqR, _, _⟩
    · exact hsep.2.2.2.2.2 p' hpL hpR z' hzR hzL' hpzK
    · exact hsep.2.2.2.2.2 q' hqL hqR z' hzR hzL' hqzK

/-- Minimality inheritance on `(G + pq)[B]`: if `G.IsMinMConnExcept a b` with
`(¬ (a ∈ B ∧ b ∈ B) ∨ s(a, b) = s(p, q))` and `shrinkGraph G B p q z` is `IsMConnected`, then
`((G + pq)[B]).IsMinMConnExcept ⟨p, hpB⟩ ⟨q, hqB⟩`. -/
theorem IsMPendant.isMinMConnExcept_induce {G : SimpleGraph V} {B : Finset V} {p q z v a b : V}
    (h : G.IsMPendant B p q z v) (hmin : G.IsMinMConnExcept a b)
    (hab_out : ¬ (a ∈ B ∧ b ∈ B) ∨ s(a, b) = s(p, q))
    (hGt : (shrinkGraph G B p q z).IsMConnected) :
    ((G.addEdge p q).induce (B : Set V)).IsMinMConnExcept ⟨p, h.2.2.1⟩ ⟨q, h.2.2.2.1⟩ := by
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, hvB, hzv, hHB, hcr⟩ := h
  refine ⟨hHB, fun e he hne hdel ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy_add : (G.addEdge p q).Adj x.1 y.1 := he
    have hxy_ne_pq : s(x.1, y.1) ≠ s(p, q) := fun heq ↦ hne (by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
    have hxyG : G.Adj x.1 y.1 := ((G.addEdge_adj p q x.1 y.1).mp hxy_add).resolve_right
      fun ⟨_, hp⟩ ↦ hxy_ne_pq hp
    have hxy_ne_ab : s(x.1, y.1) ≠ s(a, b) := fun heq ↦ by
      rcases hab_out with hout | hab_pq
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hout ⟨Finset.mem_coe.mp x.2, Finset.mem_coe.mp y.2⟩
        · exact hout ⟨Finset.mem_coe.mp y.2, Finset.mem_coe.mp x.2⟩
      · exact hxy_ne_pq (heq.trans hab_pq)
    let G' := G.deleteEdges {s(x.1, y.1)}
    have hH1_eq : (G'.addEdge p q).induce (B : Set V) =
        ((G.addEdge p q).induce (B : Set V)).deleteEdges {s(x, y)} := by
      ext u w; simp only [SimpleGraph.induce_adj, G', addEdge_adj, deleteEdges_adj,
        Set.mem_singleton_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨hne', hpair⟩)
        · exact ⟨Or.inl h1, fun heq ↦ h2 (by
            rcases Sym2.eq_iff.mp heq with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h3, congrArg Subtype.val h4⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h3, congrArg Subtype.val h4⟩))⟩
        · refine ⟨Or.inr ⟨hne', hpair⟩, fun heq ↦ hxy_ne_pq ?_⟩
          rw [← hpair]
          rcases Sym2.eq_iff.mp heq with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h3.symm,
              congrArg Subtype.val h4.symm⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h4.symm,
              congrArg Subtype.val h3.symm⟩)
      · rintro ⟨hG | ⟨hne', hpair⟩, hne_xy⟩
        · refine Or.inl ⟨hG, fun heq ↦ hne_xy ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h3, Subtype.ext h4⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h3, Subtype.ext h4⟩)
        · exact Or.inr ⟨hne', hpair⟩
    have hGt_eq : shrinkGraph G' B p q z = shrinkGraph G B p q z := by
      ext u w
      by_cases huB : u.1 ∈ B
      · by_cases hwB : w.1 ∈ B
        · have hu_t : u.1 ∈ ({p, q, z} : Finset V) := by
            rcases mem_shrinkSet.mp (Finset.mem_coe.mp u.2) with h1 | h1 | h1 | h1
            · exact (h1 huB).elim
            · simp [h1]
            · simp [h1]
            · simp [h1]
          have hw_t : w.1 ∈ ({p, q, z} : Finset V) := by
            rcases mem_shrinkSet.mp (Finset.mem_coe.mp w.2) with h1 | h1 | h1 | h1
            · exact (h1 hwB).elim
            · simp [h1]
            · simp [h1]
            · simp [h1]
          constructor <;> intro hadj
          · exact shrinkGraph_adj_of_mem_triple hu_t hw_t hadj.ne
          · exact shrinkGraph_adj_of_mem_triple hu_t hw_t hadj.ne
        · have hwc : w.1 ∈ Bᶜ := Finset.mem_compl.mpr hwB
          rw [adj_comm (shrinkGraph G' _ _ _ _), adj_comm (shrinkGraph G _ _ _ _),
            shrinkGraph_adj_of_mem_compl hpB hqB hzB hwc,
            shrinkGraph_adj_of_mem_compl hpB hqB hzB hwc]
          have hne_w : s(w.1, u.1) ≠ s(x.1, y.1) := fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hwB (h1 ▸ Finset.mem_coe.mp x.2)
            · exact hwB (h1 ▸ Finset.mem_coe.mp y.2)
          simp [G', deleteEdges_adj, hne_w]
      · have huc : u.1 ∈ Bᶜ := Finset.mem_compl.mpr huB
        rw [shrinkGraph_adj_of_mem_compl hpB hqB hzB huc,
          shrinkGraph_adj_of_mem_compl hpB hqB hzB huc]
        have hne_u : s(u.1, w.1) ≠ s(x.1, y.1) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact huB (h1 ▸ Finset.mem_coe.mp x.2)
          · exact huB (h1 ▸ Finset.mem_coe.mp y.2)
        simp [G', deleteEdges_adj, hne_u]
    have hzv' : G'.Adj z v := deleteEdges_adj.mpr ⟨hzv, fun heq ↦ by
      simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hvB (h2 ▸ Finset.mem_coe.mp y.2)
      · exact hvB (h2 ▸ Finset.mem_coe.mp x.2)⟩
    have hG'M : G'.IsMConnected := isMConnected_of_shrink_gluing hpB hqB hzB hpq hpz hqz hvB hzv'
      (fun u hu w hw hadj ↦ hcr u hu w hw (G.deleteEdges_le _ hadj))
      (hH1_eq.symm ▸ hdel) (hGt_eq.symm ▸ hGt)
    exact hmin.2 s(x.1, y.1) (G.mem_edgeSet.mpr hxyG) hxy_ne_ab hG'M

/-- Minimality inheritance on `shrinkGraph G B p q z`: if `G.IsMinMConnected` and
`shrinkGraph G B p q z` is `IsMConnected`, then `(shrinkGraph G B p q z).IsMinMConnExcept p' q'`. -/
theorem IsMPendant.isMinMConnExcept_shrinkGraph {G : SimpleGraph V} {B : Finset V} {p q z v : V}
    (h : G.IsMPendant B p q z v) (hmin : G.IsMinMConnected)
    (hGt : (shrinkGraph G B p q z).IsMConnected) :
    (shrinkGraph G B p q z).IsMinMConnExcept
      ⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩
      ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩ := by
  classical
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, hvB, hzv, hHB, hcr⟩ := h
  let S := shrinkSet B p q z
  let Gt := shrinkGraph G B p q z
  let p' : ↥(S : Set V) := ⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩
  let q' : ↥(S : Set V) := ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let z' : ↥(S : Set V) := ⟨z, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let v' : ↥(S : Set V) := ⟨v, mem_shrinkSet.mpr (Or.inl hvB)⟩
  refine ⟨hGt, fun e he hne hdel ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy_Gt : Gt.Adj x y := he
    -- If `x = z'` or `y = z'`, deleting `e` drops `deg z'` to `≤ 2`, contradicting `IsMConnected`
    by_cases hxz : x = z' ∨ y = z'
    · have hsub_z : (Gt.deleteEdges {s(x, y)}).neighborFinset z' ⊆
          ({p', q', v'} : Finset ↥(S : Set V)).erase (if x = z' then y else x) := by
        intro u hu
        have hadj_del : (Gt.deleteEdges {s(x, y)}).Adj z' u :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp hu
        obtain ⟨hadj, hne_e⟩ := deleteEdges_adj.mp hadj_del
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · split_ifs with hx'
          · intro huy; exact hne_e (by simp [hx', huy])
          · have hy' : y = z' := hxz.resolve_left hx'
            intro hux; exact hne_e (by simp [hy', hux, Sym2.eq_swap])
        · exact shrinkGraph_z_adj_mem_triple h hadj
      have hmem_other : (if x = z' then y else x) ∈ ({p', q', v'} : Finset ↥(S : Set V)) := by
        have hother_adj : Gt.Adj z' (if x = z' then y else x) := by
          split_ifs with hx'
          · exact hx' ▸ hxy_Gt
          · exact (hxz.resolve_left hx') ▸ hxy_Gt.symm
        exact shrinkGraph_z_adj_mem_triple h hother_adj
      have hdeg3 := hdel.three_le_degree z'
      change 3 ≤ (Gt.deleteEdges {s(x, y)}).degree z' at hdeg3
      have hle2 : (Gt.deleteEdges {s(x, y)}).degree z' ≤ 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have h3 : ({p', q', v'} : Finset ↥(S : Set V)).card ≤ 3 := by
          calc ({p', q', v'} : Finset _).card ≤ ({q', v'} : Finset _).card + 1 :=
              Finset.card_insert_le _ _
            _ ≤ ({v'} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ = 3 := by simp
        have h2 := Finset.card_erase_of_mem hmem_other
        exact (Finset.card_le_card hsub_z).trans (by omega)
      omega
    · push Not at hxz
      -- Neither `x` nor `y` is `z'`, and `s(x, y) ≠ s(p', q')`, so at least one lies in `Bᶜ`!
      have hnot_both_B : ¬ (x.1 ∈ B ∧ y.1 ∈ B) := by
        rintro ⟨hxB, hyB⟩
        have hxt : x = p' ∨ x = q' := by
          rcases mem_shrinkSet.mp (Finset.mem_coe.mp x.2) with h1 | h1 | h1 | h1
          · exact (h1 hxB).elim
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Subtype.ext h1)
          · exact (hxz.1 (Subtype.ext h1)).elim
        have hyt : y = p' ∨ y = q' := by
          rcases mem_shrinkSet.mp (Finset.mem_coe.mp y.2) with h1 | h1 | h1 | h1
          · exact (h1 hyB).elim
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Subtype.ext h1)
          · exact (hxz.2 (Subtype.ext h1)).elim
        rcases hxt with rfl | rfl <;> rcases hyt with rfl | rfl
        · exact hxy_Gt.ne rfl
        · exact hne rfl
        · exact hne Sym2.eq_swap
        · exact hxy_Gt.ne rfl
      have hxyG : G.Adj x.1 y.1 := by
        by_cases hxB : x.1 ∈ B
        · have hyc : y.1 ∈ Bᶜ := Finset.mem_compl.mpr fun hyB ↦ hnot_both_B ⟨hxB, hyB⟩
          exact ((shrinkGraph_adj_of_mem_compl hpB hqB hzB hyc).mp hxy_Gt.symm).symm
        · exact (shrinkGraph_adj_of_mem_compl hpB hqB hzB (Finset.mem_compl.mpr hxB)).mp hxy_Gt
      let G' := G.deleteEdges {s(x.1, y.1)}
      have hH1_eq : (G'.addEdge p q).induce (B : Set V) = (G.addEdge p q).induce (B : Set V) := by
        ext u w; simp only [SimpleGraph.induce_adj, G', addEdge_adj, deleteEdges_adj,
          Set.mem_singleton_iff]
        have hne_uw : s(u.1, w.1) ≠ s(x.1, y.1) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hnot_both_B ⟨h1 ▸ Finset.mem_coe.mp u.2, h2 ▸ Finset.mem_coe.mp w.2⟩
          · exact hnot_both_B ⟨h2 ▸ Finset.mem_coe.mp w.2, h1 ▸ Finset.mem_coe.mp u.2⟩
        simp [hne_uw]
      have hGt_eq : shrinkGraph G' B p q z = Gt.deleteEdges {s(x, y)} := by
        ext u w
        by_cases huB : u.1 ∈ B
        · by_cases hwB : w.1 ∈ B
          · have hu_t : u.1 ∈ ({p, q, z} : Finset V) := by
              rcases mem_shrinkSet.mp (Finset.mem_coe.mp u.2) with h1 | h1 | h1 | h1
              · exact (h1 huB).elim
              · simp [h1]
              · simp [h1]
              · simp [h1]
            have hw_t : w.1 ∈ ({p, q, z} : Finset V) := by
              rcases mem_shrinkSet.mp (Finset.mem_coe.mp w.2) with h1 | h1 | h1 | h1
              · exact (h1 hwB).elim
              · simp [h1]
              · simp [h1]
              · simp [h1]
            have hne_uw : s(u, w) ≠ s(x, y) := fun heq ↦ by
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnot_both_B ⟨huB, hwB⟩
              · exact hnot_both_B ⟨hwB, huB⟩
            simp only [deleteEdges_adj, Set.mem_singleton_iff, hne_uw, not_false_eq_true, and_true]
            constructor <;> intro hadj
            · exact shrinkGraph_adj_of_mem_triple hu_t hw_t hadj.ne
            · exact shrinkGraph_adj_of_mem_triple hu_t hw_t hadj.ne
          · have hwc : w.1 ∈ Bᶜ := Finset.mem_compl.mpr hwB
            rw [deleteEdges_adj, adj_comm (shrinkGraph G' _ _ _ _), adj_comm Gt,
              shrinkGraph_adj_of_mem_compl hpB hqB hzB hwc,
              shrinkGraph_adj_of_mem_compl hpB hqB hzB hwc]
            simp only [G', deleteEdges_adj, Set.mem_singleton_iff]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨h1, fun heq ↦ h2 (by
                rcases Sym2.eq_iff.mp heq with ⟨h3, h4⟩ | ⟨h3, h4⟩
                · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h4, congrArg Subtype.val h3⟩)
                · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h4,
                    congrArg Subtype.val h3⟩))⟩
            · rintro ⟨h1, h2⟩
              exact ⟨h1, fun heq ↦ h2 (by
                rcases Sym2.eq_iff.mp heq with ⟨h3, h4⟩ | ⟨h3, h4⟩
                · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h4, Subtype.ext h3⟩)
                · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h4, Subtype.ext h3⟩))⟩
        · have huc : u.1 ∈ Bᶜ := Finset.mem_compl.mpr huB
          rw [deleteEdges_adj, shrinkGraph_adj_of_mem_compl hpB hqB hzB huc,
            shrinkGraph_adj_of_mem_compl hpB hqB hzB huc]
          simp only [G', deleteEdges_adj, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun heq ↦ h2 (by
              rcases Sym2.eq_iff.mp heq with ⟨h3, h4⟩ | ⟨h3, h4⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h3, congrArg Subtype.val h4⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h3, congrArg Subtype.val h4⟩))⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun heq ↦ h2 (by
              rcases Sym2.eq_iff.mp heq with ⟨h3, h4⟩ | ⟨h3, h4⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h3, Subtype.ext h4⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h3, Subtype.ext h4⟩))⟩
      have hzv' : G'.Adj z v := deleteEdges_adj.mpr ⟨hzv, fun heq ↦ by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxz.1 (Subtype.ext h1.symm)
        · exact hxz.2 (Subtype.ext h1.symm)⟩
      have hG'M : G'.IsMConnected := isMConnected_of_shrink_gluing hpB hqB hzB hpq hpz hqz hvB hzv'
        (fun u hu w hw hadj ↦ hcr u hu w hw (G.deleteEdges_le _ hadj))
        (hH1_eq.symm ▸ hHB) (hGt_eq.symm ▸ hdel)
      exact hmin.2 s(x.1, y.1) (G.mem_edgeSet.mpr hxyG) hG'M

end ShrinkMConn

end SimpleGraph
