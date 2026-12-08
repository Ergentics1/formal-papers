module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.CircuitAdmissible
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.ShrinkTransfer

/-!
# Berg–Jordán $3$-Admissible Vertex Existence Theorem

This module proves the Berg–Jordán combinatorial reduction theorem for $3$-connected planar
circuits (`IsPlanarCircuit.exists_isThreeAdm_avoid_edge_vertex`): every $3$-connected planar
circuit `G` on at least $5$ vertices, together with an edge `ab` and a vertex `c`, admits a
$3$-admissible vertex `w ∉ {a, b, c}`.

The proof combines:
1. Pure circuit-admissibility (`CircuitAdmissible.exists_isCircuitAdm_avoid_edge_vertex`);
2. Minimal $1$-pendants with external degree $\\ge 2$ (`exists_minimal_threeConn_extDeg`),
   forcing degree $\\ge 4$ for the attachment vertices in `shrinkGraph G B p q z`;
3. Strong induction on `Fintype.card V` via `PendantTransfer` and `ShrinkTransfer`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

section MinimalPendantExtDeg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `G.oneReduce v x y` fails to be $3$-connected, `G` admits a $1$-pendant `(B, p, q, z, v)`
in which both `p` and `q` have at least two `G`-neighbors outside `B`. -/
private lemma exists_isOnePendant_extDeg_of_not_threeConn {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3)
    {v x y : V} (hadm : G.IsCircuitAdmAt v x y)
    (hnot3 : ¬ (G.oneReduce v x y).IsVertexConnected 3) :
    ∃ B : Finset V, ∃ p q z : V,
      G.IsOnePendant B p q z v ∧
      2 ≤ (G.neighborFinset p ∩ Bᶜ).card ∧
      2 ≤ (G.neighborFinset q ∩ Bᶜ).card := by
  classical
  have ⟨hdeg, hvx, hvy, hxy, _, hG₁⟩ := hadm
  obtain ⟨A, B, p, q, z, hAB_union, hAB_inter, hpq, hA4, hB4, hvA, hvB, hxA, hyA, hxy_notB,
    hnadj_pq, hvz, hzB, hzA, hvnbrs, hBcrit, hno_cross, hdp_A, hdq_A, _, _⟩ :=
    extract_twoSep_of_oneReduce hG h3 hadm hnot3
  have hpAB : p ∈ A ∩ B := hAB_inter.symm ▸ Finset.mem_insert_self p {q}
  have hqAB : q ∈ A ∩ B := hAB_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hpB : p ∈ B := (Finset.mem_inter.mp hpAB).2
  have hqB : q ∈ B := (Finset.mem_inter.mp hqAB).2
  have hpz : p ≠ z := fun h ↦ hzA (h ▸ (Finset.mem_inter.mp hpAB).1)
  have hqz : q ≠ z := fun h ↦ hzA (h ▸ (Finset.mem_inter.mp hqAB).1)
  have hBlt : B.card + 1 < Fintype.card V := by
    have hcu := Finset.card_union_add_card_inter A B
    rw [hAB_union, hAB_inter, Finset.card_compl, Finset.card_singleton,
      Finset.card_pair hpq] at hcu
    omega
  have hcross : G.crossEdgeFinset (B \ {p, q}) Bᶜ = {s(z, v)} := by
    ext e
    simp only [mem_crossEdgeFinset, mem_edgeFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨heG, a, ha, b, hb, rfl⟩
      have haB := (Finset.mem_sdiff.mp ha).1
      have hapq := (Finset.mem_sdiff.mp ha).2
      have hbB := Finset.mem_compl.mp hb
      have haA : a ∉ A := fun haA' ↦ hapq (hAB_inter ▸ Finset.mem_inter.mpr ⟨haA', haB⟩)
      by_cases hbv : b = v
      · subst hbv
        have haN : a ∈ ({x, y, z} : Finset V) :=
          hvnbrs ▸ (G.mem_neighborFinset b a).mpr heG.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at haN
        rcases haN with rfl | rfl | rfl
        · exact (haA hxA).elim
        · exact (haA hyA).elim
        · rfl
      · have hbA : b ∈ A :=
          (Finset.mem_union.mp (hAB_union.symm ▸ Finset.mem_compl.mpr
            (Finset.notMem_singleton.mpr hbv))).resolve_right hbB
        exact (hno_cross b hbA hbB a haB haA ((G.addEdge_adj x y b a).mpr (Or.inl heG.symm))).elim
    · rintro rfl
      exact ⟨hvz.symm, z, Finset.mem_sdiff.mpr ⟨hzB, by simp [hpz.symm, hqz.symm]⟩,
        v, Finset.mem_compl.mpr hvB, rfl⟩
  -- `(G + pq)[B]` is a planar circuit via cleavage of `G.oneReduce v x y`
  have hGB : ((G.addEdge p q).induce (B : Set V)).IsPlanarCircuit := by
    let liftV : Finset V → Finset {u : V // u ≠ v} := fun T ↦ Finset.univ.filter fun r ↦ r.1 ∈ T
    have hcard_lift : ∀ T : Finset V, v ∉ T → (liftV T).card = T.card := by
      intro T hvT
      let f : {u : V // u ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hmap : (liftV T).map f = T := by
        ext t; simp only [liftV, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro ht; exact ⟨⟨t, fun h ↦ hvT (h ▸ ht)⟩, ht, rfl⟩
      rw [← Finset.card_map f, hmap]
    have hpv : p ≠ v := fun h ↦ hvB (h ▸ hpB)
    have hqv : q ≠ v := fun h ↦ hvB (h ▸ hqB)
    have hsep1 : IsTwoSep (G.oneReduce v x y) (liftV A) (liftV B) ⟨p, hpv⟩ ⟨q, hqv⟩ := by
      refine ⟨?_, ?_, fun h ↦ hpq (congrArg Subtype.val h), ?_, ?_, ?_⟩
      · ext r; simp only [liftV, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact Finset.mem_union.mp (hAB_union.symm ▸ Finset.mem_compl.mpr (by simp [r.2]))
      · ext r; simp only [liftV, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          have hpq' : r.1 ∈ ({p, q} : Finset V) := hAB_inter ▸ Finset.mem_inter.mpr ⟨h1, h2⟩
          rcases Finset.mem_insert.mp hpq' with h' | h'
          · exact Or.inl (Subtype.ext h')
          · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h'))
        · rintro (rfl | rfl)
          · exact Finset.mem_inter.mp hpAB
          · exact Finset.mem_inter.mp hqAB
      · rw [hcard_lift A hvA]; omega
      · rw [hcard_lift B hvB]; omega
      · intro r hrA hrB t htB htA hadj
        simp only [liftV, Finset.mem_filter, Finset.mem_univ, true_and] at hrA hrB htB htA
        have hadd : (G.addEdge x y).Adj r.1 t.1 := by
          rcases (G.oneReduce_adj v x y r t).mp hadj with h1 | ⟨hne, h2⟩
          · exact (G.addEdge_adj x y r.1 t.1).mpr (Or.inl h1)
          · exact (G.addEdge_adj x y r.1 t.1).mpr (Or.inr ⟨hne, h2⟩)
        exact hno_cross r.1 hrA hrB t.1 htB htA hadd
    have hGB1 := (hG₁.cleave_twoSep hsep1).2.2.2.2.2.2
    have hiso : (((G.oneReduce v x y).addEdge ⟨p, hpv⟩ ⟨q, hqv⟩).induce (liftV B : Set _)) ≃g
        (G.addEdge p q).induce (B : Set V) :=
      { toFun := fun r ↦ ⟨r.1.1, Finset.mem_coe.mpr (by
          have hr := Finset.mem_coe.mp r.2
          simp only [liftV, Finset.mem_filter, Finset.mem_univ, true_and] at hr; exact hr)⟩
        invFun := fun r ↦ ⟨⟨r.1, fun h ↦ hvB (h ▸ Finset.mem_coe.mp r.2)⟩, Finset.mem_coe.mpr (by
          simp only [liftV, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_coe.mp r.2)⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := by
          intro r t
          change (G.addEdge p q).Adj r.1.1 t.1.1 ↔
            ((G.oneReduce v x y).addEdge ⟨p, hpv⟩ ⟨q, hqv⟩).Adj r.1 t.1
          have hrB : r.1.1 ∈ B := by
            have := Finset.mem_coe.mp r.2
            simp only [liftV, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
          have htB : t.1.1 ∈ B := by
            have := Finset.mem_coe.mp t.2
            simp only [liftV, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
          simp only [addEdge_adj, oneReduce_adj, Sym2.eq_iff]
          constructor
          · rintro (h1 | ⟨hne, h2⟩)
            · exact Or.inl (Or.inl h1)
            · refine Or.inr ⟨fun h ↦ hne (congrArg Subtype.val h), ?_⟩
              rcases h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2'⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2'⟩
          · rintro ((h1 | ⟨_, h2⟩) | ⟨hne, h2⟩)
            · exact Or.inl h1
            · exfalso
              rcases h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
              · exact hxy_notB ⟨h1 ▸ hrB, h2' ▸ htB⟩
              · exact hxy_notB ⟨h2' ▸ htB, h1 ▸ hrB⟩
            · refine Or.inr ⟨fun h ↦ hne (Subtype.ext h), ?_⟩
              rcases h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
              · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩
              · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩ }
    exact hiso.isPlanarCircuit_iff.mp hGB1
  have hext : ∀ c : V,
      2 ≤ ((A \ B).filter fun t ↦ G.Adj c t ∨ (c ≠ t ∧ s(c, t) = s(x, y))).card →
      2 ≤ (G.neighborFinset c ∩ Bᶜ).card := by
    intro c hc2
    let F := (A \ B).filter fun t ↦ G.Adj c t ∨ (c ≠ t ∧ s(c, t) = s(x, y))
    change 2 ≤ F.card at hc2
    by_cases hcx : c = x
    · subst hcx
      have hsub : insert v (F.erase y) ⊆ G.neighborFinset c ∩ Bᶜ := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c t).mpr hvx.symm,
            Finset.mem_compl.mpr hvB⟩
        · have hty : t ≠ y := Finset.ne_of_mem_erase ht'
          obtain ⟨htAB, h1 | ⟨_, h2⟩⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase ht')
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c t).mpr h1,
              Finset.mem_compl.mpr (Finset.mem_sdiff.mp htAB).2⟩
          · exfalso; rcases Sym2.eq_iff.mp h2 with ⟨_, h2'⟩ | ⟨h1', _⟩
            · exact hty h2'
            · exact hxy h1'
      have hv_not : v ∉ F.erase y := fun h ↦
        hvA (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1).1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not] at hle
      have her := Finset.pred_card_le_card_erase (s := F) (a := y)
      omega
    · by_cases hcy : c = y
      · subst hcy
        have hsub : insert v (F.erase x) ⊆ G.neighborFinset c ∩ Bᶜ := by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c t).mpr hvy.symm,
              Finset.mem_compl.mpr hvB⟩
          · have htx : t ≠ x := Finset.ne_of_mem_erase ht'
            obtain ⟨htAB, h1 | ⟨_, h2⟩⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase ht')
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c t).mpr h1,
                Finset.mem_compl.mpr (Finset.mem_sdiff.mp htAB).2⟩
            · exfalso; rcases Sym2.eq_iff.mp h2 with ⟨h1', _⟩ | ⟨_, h2'⟩
              · exact hxy h1'.symm
              · exact htx h2'
        have hv_not : v ∉ F.erase x := fun h ↦
          hvA (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_not] at hle
        have her := Finset.pred_card_le_card_erase (s := F) (a := x)
        omega
      · have hsub : F ⊆ G.neighborFinset c ∩ Bᶜ := by
          intro t ht
          obtain ⟨htAB, h1 | ⟨_, h2⟩⟩ := Finset.mem_filter.mp ht
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c t).mpr h1,
              Finset.mem_compl.mpr (Finset.mem_sdiff.mp htAB).2⟩
          · exfalso; rcases Sym2.eq_iff.mp h2 with ⟨h1', _⟩ | ⟨h1', _⟩
            · exact hcx h1'
            · exact hcy h1'
        exact hc2.trans (Finset.card_le_card hsub)
  exact ⟨B, p, q, z,
    ⟨hB4, hBlt, hpB, hqB, hzB, hpq, hpz, hqz, hnadj_pq, hvB, hvz.symm, hBcrit, hGB, hcross⟩,
    hext p hdp_A, hext q hdq_A⟩

/-- Every $1$-pendant `(B₀, p₀, q₀, z₀, v)` with external degrees $\ge 2$ at `p₀, q₀` contains a
minimal $1$-pendant `(B, p, q, z, v)` whose cleaved side `(G + pq)[B]` is $3$-connected and whose
attachment vertices `p, q` still have external degrees $\ge 2$ outside `B`. -/
private lemma exists_minimal_threeConn_extDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : G.IsVertexConnected 3) {B₀ : Finset V} {p₀ q₀ z₀ v : V}
    (h₀ : G.IsOnePendant B₀ p₀ q₀ z₀ v)
    (hp₀ : 2 ≤ (G.neighborFinset p₀ ∩ B₀ᶜ).card)
    (hq₀ : 2 ≤ (G.neighborFinset q₀ ∩ B₀ᶜ).card) :
    ∃ B : Finset V, ∃ p q z : V,
      G.IsOnePendant B p q z v ∧
      ((G.addEdge p q).induce (B : Set V)).IsVertexConnected 3 ∧
      2 ≤ (G.neighborFinset p ∩ Bᶜ).card ∧
      2 ≤ (G.neighborFinset q ∩ Bᶜ).card := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ B : Finset V, ∃ p q z : V, B.card = n ∧ G.IsOnePendant B p q z v ∧
      2 ≤ (G.neighborFinset p ∩ Bᶜ).card ∧ 2 ≤ (G.neighborFinset q ∩ Bᶜ).card
  have hex : ∃ n, P n := ⟨B₀.card, B₀, p₀, q₀, z₀, rfl, h₀, hp₀, hq₀⟩
  let m := Nat.find hex
  obtain ⟨B, p, q, z, hBm, hB, hp2, hq2⟩ := Nat.find_spec hex
  refine ⟨B, p, q, z, hB, ?_, hp2, hq2⟩
  by_contra hnot3
  have ⟨hB4, hBlt, hpB, hqB, hzB, hpq, hpz, hqz, _, hvB, hzv, _, hGB, _⟩ := hB
  have hGB_card : Fintype.card ↥(B : Set V) = B.card :=
    Fintype.card_of_subtype B (fun _ ↦ Finset.mem_coe)
  obtain ⟨C₀', D₀', a₀', b₀', hsep₀⟩ :=
    exists_isTwoSep_of_not_isVertexConnected_three (by omega) hGB.isVertexConnected_two hnot3
  let p' : ↥(B : Set V) := ⟨p, hpB⟩
  let q' : ↥(B : Set V) := ⟨q, hqB⟩
  have hpq_adj : ((G.addEdge p q).induce (B : Set V)).Adj p' q' := by
    change (G.addEdge p q).Adj p q
    exact (G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩)
  have hor : (p' ∈ C₀' ∧ q' ∈ C₀') ∨ (p' ∈ D₀' ∧ q' ∈ D₀') := by
    by_contra hneither; push Not at hneither
    rcases Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ p') with hpC | hpD
    · have hqC := hneither.1 hpC
      have hqD := (Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ q')).resolve_left hqC
      exact hsep₀.2.2.2.2.2 p' hpC (fun h ↦ hneither.2 h hqD) q' hqD hqC hpq_adj
    · have hqD := hneither.2 hpD
      have hqC := (Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ q')).resolve_right hqD
      exact hsep₀.2.2.2.2.2 q' hqC hqD p' hpD (fun h ↦ hneither.1 h hqC) hpq_adj.symm
  obtain ⟨C', D', a', b', hsep, hpC', hqC'⟩ :
      ∃ C' D' : Finset ↥(B : Set V), ∃ a' b' : ↥(B : Set V),
        IsTwoSep ((G.addEdge p q).induce (B : Set V)) C' D' a' b' ∧ p' ∈ C' ∧ q' ∈ C' := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨C₀', D₀', a₀', b₀', hsep₀, h1, h2⟩
    · exact ⟨D₀', C₀', a₀', b₀', hsep₀.symm, h1, h2⟩
  have ⟨hnadj_ab', hC4', hD4', _, hDcrit', _, hGD'⟩ := hGB.cleave_twoSep hsep
  have hpq_notD' : ¬ (p' ∈ D' ∧ q' ∈ D') := by
    rintro ⟨hpD', hqD'⟩
    have hp_ab : p' ∈ ({a', b'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hpC', hpD'⟩
    have hq_ab : q' ∈ ({a', b'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hqC', hqD'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_ab hq_ab
    rcases hp_ab with h1 | h1 <;> rcases hq_ab with h2 | h2
    · exact hpq (congrArg Subtype.val (h1.trans h2.symm))
    · exact hnadj_ab' (h1 ▸ h2 ▸ hpq_adj)
    · exact hnadj_ab' (h1 ▸ h2 ▸ hpq_adj.symm)
    · exact hpq (congrArg Subtype.val (h1.trans h2.symm))
  let emb : ↥(B : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let C : Finset V := C'.map emb
  let D : Finset V := D'.map emb
  let a : V := a'.1
  let b : V := b'.1
  have hab : a ≠ b := fun h ↦ hsep.2.2.1 (Subtype.ext h)
  have hCcard : C.card = C'.card := Finset.card_map emb
  have hDcard : D.card = D'.card := Finset.card_map emb
  have hCD_union : C ∪ D = B := by
    ext u; simp only [C, D, emb, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) <;> exact Finset.mem_coe.mp r.2
    · intro huB
      rcases Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ (⟨u, huB⟩ : ↥(B : Set V))) with
        hC | hD
      · exact Or.inl ⟨⟨u, huB⟩, hC, rfl⟩
      · exact Or.inr ⟨⟨u, huB⟩, hD, rfl⟩
  have hCD_inter : C ∩ D = {a, b} := by
    ext u; simp only [C, D, emb, a, b, Finset.mem_inter, Finset.mem_map,
      Function.Embedding.coeFn_mk,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨r, hrC, rfl⟩, ⟨t, htD, htr⟩⟩
      have hrt : t = r := Subtype.ext htr
      have hr : r ∈ ({a', b'} : Finset _) :=
        hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hrC, hrt ▸ htD⟩
      rcases Finset.mem_insert.mp hr with h1 | h1
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h1))
    · rintro (rfl | rfl)
      · have hmem := Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self a' {b'})
        exact ⟨⟨a', hmem.1, rfl⟩, ⟨a', hmem.2, rfl⟩⟩
      · have hmem := Finset.mem_inter.mp
          (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))
        exact ⟨⟨b', hmem.1, rfl⟩, ⟨b', hmem.2, rfl⟩⟩
  have hDsubB : D ⊆ B := fun u hu ↦ hCD_union ▸ Finset.mem_union_right _ hu
  have hDlt : D.card < m := by
    have hcu := Finset.card_union_add_card_inter C D
    rw [hCD_union, hCD_inter, Finset.card_pair hab] at hcu
    omega
  have haD : a ∈ D := (Finset.mem_inter.mp (hCD_inter.symm ▸ Finset.mem_insert_self a {b})).2
  have hbD : b ∈ D := (Finset.mem_inter.mp
    (hCD_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
  have hnadj_ab : ¬ G.Adj a b := fun hadj ↦ hnadj_ab' (Or.inl hadj)
  have hvD : v ∉ D := fun h ↦ hvB (hDsubB h)
  have hDsdiff_sub : D \ {a, b} ⊆ B \ {p, q} := by
    intro u hu
    obtain ⟨huD, huab⟩ := Finset.mem_sdiff.mp hu
    refine Finset.mem_sdiff.mpr ⟨hDsubB huD, fun hupq ↦ ?_⟩
    have huC : u ∈ C := by
      rcases Finset.mem_insert.mp hupq with rfl | huq
      · exact Finset.mem_map.mpr ⟨p', hpC', rfl⟩
      · rw [Finset.mem_singleton.mp huq]; exact Finset.mem_map.mpr ⟨q', hqC', rfl⟩
    exact huab (hCD_inter ▸ Finset.mem_inter.mpr ⟨huC, huD⟩)
  have hno_cross_CD : ∀ u ∈ C, u ∉ D → ∀ w ∈ D, w ∉ C → ¬ G.Adj u w := by
    intro u hu huD w hw hwC hadj
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    exact hsep.2.2.2.2.2 u' hu' (fun h ↦ huD (Finset.mem_map.mpr ⟨u', h, rfl⟩))
      w' hw' (fun h ↦ hwC (Finset.mem_map.mpr ⟨w', h, rfl⟩)) (Or.inl hadj)
  have hz_in_Dsdiff : z ∈ D \ {a, b} := by
    by_contra hz_not
    have hGsep : IsTwoSep G (Dᶜ ∪ {a, b}) D a b := by
      refine ⟨?_, ?_, hab, ?_, by omega, ?_⟩
      · ext u; simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
        by_cases hu : u ∈ D
        · exact Or.inr hu
        · exact Or.inl (Or.inl hu)
      · ext u; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
        constructor
        · rintro ⟨hu | hu, huD⟩
          · exact (hu huD).elim
          · exact hu
        · intro hu; refine ⟨Or.inr hu, ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | h
          · exact haD
          · rw [Finset.mem_singleton.mp h]; exact hbD
      · have hsub : ({a, b, v} : Finset V) ⊆ Dᶜ ∪ {a, b} := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Finset.mem_union_right _ (Finset.mem_insert_self a {b})
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hvD)
        have hav : a ≠ v := fun h ↦ hvD (h ▸ haD)
        have hbv : b ≠ v := fun h ↦ hvD (h ▸ hbD)
        have h3v : ({a, b, v} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hbv]; simp [hab, hav]
        exact h3v ▸ Finset.card_le_card hsub
      · intro u hu huD w hw hwDc hadj
        have hw_ab : w ∉ ({a, b} : Finset V) := fun h ↦ hwDc (Finset.mem_union_right _ h)
        have hw_sdiff : w ∈ D \ {a, b} := Finset.mem_sdiff.mpr ⟨hw, hw_ab⟩
        by_cases huB : u ∈ B
        · have huC : u ∈ C :=
            (Finset.mem_union.mp (hCD_union.symm ▸ huB)).resolve_right huD
          have hwC : w ∉ C := fun h ↦ hw_ab (hCD_inter ▸ Finset.mem_inter.mpr ⟨h, hw⟩)
          exact hno_cross_CD u huC huD w hw hwC hadj
        · have hzw := hB.eq_zv_of_adj (hDsdiff_sub hw_sdiff) (Finset.mem_compl.mpr huB) hadj.symm
          exact hz_not (hzw.1 ▸ hw_sdiff)
    exact hGsep.not_isVertexConnected_three h3
  have hzD : z ∈ D := (Finset.mem_sdiff.mp hz_in_Dsdiff).1
  have haz : a ≠ z := fun h ↦ (Finset.mem_sdiff.mp hz_in_Dsdiff).2 (by simp [h])
  have hbz : b ≠ z := fun h ↦ (Finset.mem_sdiff.mp hz_in_Dsdiff).2 (by simp [h])
  have hcrossD : G.crossEdgeFinset (D \ {a, b}) Dᶜ = {s(z, v)} := by
    ext e; simp only [mem_crossEdgeFinset, mem_edgeFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨heG, u, hu, w, hw, rfl⟩
      have huD := (Finset.mem_sdiff.mp hu).1
      have hwD := Finset.mem_compl.mp hw
      by_cases hwB : w ∈ B
      · have hwC := (Finset.mem_union.mp (hCD_union.symm ▸ hwB)).resolve_right hwD
        have huC : u ∉ C := fun h ↦ (Finset.mem_sdiff.mp hu).2
          (hCD_inter ▸ Finset.mem_inter.mpr ⟨h, huD⟩)
        exact (hno_cross_CD w hwC hwD u huD huC heG.symm).elim
      · obtain ⟨rfl, rfl⟩ :=
          hB.eq_zv_of_adj (hDsdiff_sub hu) (Finset.mem_compl.mpr hwB) heG
        rfl
    · rintro rfl; exact ⟨hzv, z, hz_in_Dsdiff, v, Finset.mem_compl.mpr hvD, rfl⟩
  have hD_iso : ((G.addEdge p q).induce (B : Set V)).induce (D' : Set _) ≃g G.induce (D : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦
        have hy : ∃ x ∈ D', x.1 = y.1 := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        have hyB : y.1 ∈ (B : Set V) := by obtain ⟨x, _, hx⟩ := hy; exact hx ▸ x.2
        ⟨⟨y.1, hyB⟩, Finset.mem_coe.mpr (by
          obtain ⟨x, hx, hxeq⟩ := hy
          have heq : (⟨y.1, hyB⟩ : ↥(B : Set V)) = x := Subtype.ext hxeq.symm
          exact heq ▸ hx)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by
        intro x y
        change G.Adj x.1.1 y.1.1 ↔ (G.addEdge p q).Adj x.1.1 y.1.1
        rw [addEdge_adj, Sym2.eq_iff]
        constructor
        · exact Or.inl
        · rintro (h1 | ⟨_, h2⟩)
          · exact h1
          · exfalso
            rcases h2 with ⟨hxp, hyq⟩ | ⟨hxq, hyp⟩
            · exact hpq_notD' ⟨(Subtype.ext hxp : x.1 = p') ▸ Finset.mem_coe.mp x.2,
                (Subtype.ext hyq : y.1 = q') ▸ Finset.mem_coe.mp y.2⟩
            · exact hpq_notD' ⟨(Subtype.ext hyp : y.1 = p') ▸ Finset.mem_coe.mp y.2,
                (Subtype.ext hxq : x.1 = q') ▸ Finset.mem_coe.mp x.2⟩ }
  have hDcrit : G.IsCritical D := by
    have hDne : D ≠ Finset.univ := fun h ↦ hvD (h.symm ▸ Finset.mem_univ v)
    have hedge : Nat.card (G.induce (D : Set V)).edgeSet = 2 * D.card - 3 := by
      rw [← Nat.card_congr hD_iso.mapEdgeSet, hDcrit'.2.2, hDcard]
    exact ⟨hDne, by omega, hedge⟩
  have hGD_iso :
      (((G.addEdge p q).induce (B : Set V)).addEdge a' b').induce (D' : Set _) ≃g
        (G.addEdge a b).induce (D : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦
        have hy : ∃ x ∈ D', x.1 = y.1 := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        have hyB : y.1 ∈ (B : Set V) := by obtain ⟨x, _, hx⟩ := hy; exact hx ▸ x.2
        ⟨⟨y.1, hyB⟩, Finset.mem_coe.mpr (by
          obtain ⟨x, hx, hxeq⟩ := hy
          have heq : (⟨y.1, hyB⟩ : ↥(B : Set V)) = x := Subtype.ext hxeq.symm
          exact heq ▸ hx)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by
        intro x y
        change (G.addEdge a b).Adj x.1.1 y.1.1 ↔
          (((G.addEdge p q).induce (B : Set V)).addEdge a' b').Adj x.1 y.1
        simp only [addEdge_adj, SimpleGraph.induce_adj, Sym2.eq_iff]
        constructor
        · rintro (h1 | ⟨hne, h2⟩)
          · exact Or.inl (Or.inl h1)
          · refine Or.inr ⟨fun h ↦ hne (congrArg Subtype.val h), ?_⟩
            rcases h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2'⟩
            · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2'⟩
        · rintro ((h1 | ⟨_, h2⟩) | ⟨hne, h2⟩)
          · exact Or.inl h1
          · exfalso
            rcases h2 with ⟨hxp, hyq⟩ | ⟨hxq, hyp⟩
            · exact hpq_notD' ⟨(Subtype.ext hxp : x.1 = p') ▸ Finset.mem_coe.mp x.2,
                (Subtype.ext hyq : y.1 = q') ▸ Finset.mem_coe.mp y.2⟩
            · exact hpq_notD' ⟨(Subtype.ext hyp : y.1 = p') ▸ Finset.mem_coe.mp y.2,
                (Subtype.ext hxq : x.1 = q') ▸ Finset.mem_coe.mp x.2⟩
          · refine Or.inr ⟨fun h ↦ hne (Subtype.ext h), ?_⟩
            rcases h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩
            · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩ }
  have hGD : ((G.addEdge a b).induce (D : Set V)).IsPlanarCircuit :=
    hGD_iso.isPlanarCircuit_iff.mp hGD'
  have hD_pend : G.IsOnePendant D a b z v :=
    ⟨by omega, by omega, haD, hbD, hzD, hab, haz, hbz, hnadj_ab, hvD, hzv, hDcrit, hGD, hcrossD⟩
  have hBc_sub_Dc : Bᶜ ⊆ Dᶜ := Finset.compl_subset_compl.mpr hDsubB
  have hext_ab : ∀ c' : ↥(B : Set V),
      2 ≤ (((G.addEdge p q).induce (B : Set V)).neighborFinset c' ∩ (C' \ D')).card →
      2 ≤ (G.neighborFinset c'.1 ∩ Dᶜ).card := by
    intro c' hc2
    by_cases hcp : c'.1 = p
    · rw [hcp]
      exact hp2.trans (Finset.card_le_card (Finset.inter_subset_inter_left hBc_sub_Dc))
    · by_cases hcq : c'.1 = q
      · rw [hcq]
        exact hq2.trans (Finset.card_le_card (Finset.inter_subset_inter_left hBc_sub_Dc))
      · let N' := ((G.addEdge p q).induce (B : Set V)).neighborFinset c' ∩ (C' \ D')
        have hsub : N'.map emb ⊆ G.neighborFinset c'.1 ∩ Dᶜ := by
          intro t ht
          obtain ⟨r', hr', rfl⟩ := Finset.mem_map.mp ht
          obtain ⟨hadj, hrCD⟩ := Finset.mem_inter.mp hr'
          have hadj' : (G.addEdge p q).Adj c'.1 r'.1 :=
            (((G.addEdge p q).induce (B : Set V)).mem_neighborFinset c' r').mp hadj
          have hGadj : G.Adj c'.1 r'.1 := by
            rcases (G.addEdge_adj p q c'.1 r'.1).mp hadj' with h1 | ⟨_, h2⟩
            · exact h1
            · exfalso; rcases Sym2.eq_iff.mp h2 with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hcp h1
              · exact hcq h1
          have hrD : r'.1 ∉ D := fun hrD' ↦ by
            obtain ⟨t', ht', heq⟩ := Finset.mem_map.mp hrD'
            exact (Finset.mem_sdiff.mp hrCD).2 ((Subtype.ext heq : t' = r') ▸ ht')
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c'.1 r'.1).mpr hGadj,
            Finset.mem_compl.mpr hrD⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_map] at hle
        exact hc2.trans hle
  have hsep_swap : IsTwoSep ((G.addEdge p q).induce (B : Set V)) C' D' b' a' :=
    ⟨hsep.1, by rw [hsep.2.1, Finset.pair_comm], hsep.2.2.1.symm, hsep.2.2.2.1,
      hsep.2.2.2.2.1, hsep.2.2.2.2.2⟩
  have hda2 := hext_ab a' (hGB.two_le_card_nbrs_sdiff hsep)
  have hdb2 := hext_ab b' (hGB.two_le_card_nbrs_sdiff hsep_swap)
  have hle : m ≤ D.card := Nat.find_min' hex ⟨D, a, b, z, rfl, hD_pend, hda2, hdb2⟩
  omega

/-- If `p` has at least two `G`-neighbors outside `B` in a $1$-pendant `(B, p, q, z, v)`, then `p`
has degree at least $4$ in `shrinkGraph G B p q z`. -/
private lemma four_le_degree_shrinkGraph_of_extDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {p q z v : V} (h : G.IsOnePendant B p q z v)
    (hp2 : 2 ≤ (G.neighborFinset p ∩ Bᶜ).card)
    [DecidableRel (shrinkGraph G B p q z).Adj] :
    4 ≤ (shrinkGraph G B p q z).degree
      ⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩ := by
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, _, _, _, _, _, _⟩ := h
  let S := shrinkSet B p q z
  let p' : ↥(S : Set V) := ⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩
  let q' : ↥(S : Set V) := ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let z' : ↥(S : Set V) := ⟨z, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let N := G.neighborFinset p ∩ Bᶜ
  let liftN : Finset ↥(S : Set V) := Finset.univ.filter fun r ↦ r.1 ∈ N
  have hlift_card : liftN.card = N.card := by
    let f : ↥(S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : liftN.map f = N := by
      ext t; simp only [liftN, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro ht
        have htS : t ∈ S :=
          mem_shrinkSet.mpr (Or.inl (Finset.mem_compl.mp (Finset.mem_inter.mp ht).2))
        exact ⟨⟨t, htS⟩, ht, rfl⟩
    rw [← Finset.card_map f, hmap]
  have hq'_not : q' ∉ liftN := fun h' ↦
    Finset.mem_compl.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h').2).2 hqB
  have hz'_not : z' ∉ liftN := fun h' ↦
    Finset.mem_compl.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h').2).2 hzB
  have hqz' : q' ≠ z' := fun h' ↦ hqz (congrArg Subtype.val h')
  have hsub : insert q' (insert z' liftN) ⊆ (shrinkGraph G B p q z).neighborFinset p' := by
    intro r hr
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hrN
    · exact shrinkGraph_adj_of_mem_triple (by simp [p']) (by simp [q'])
        (fun h' ↦ hpq (congrArg Subtype.val h'))
    · exact shrinkGraph_adj_of_mem_triple (by simp [p']) (by simp [z'])
        (fun h' ↦ hpz (congrArg Subtype.val h'))
    · obtain ⟨hpr, hrc⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp hrN).2
      exact ((shrinkGraph_adj_of_mem_compl hpB hqB hzB hrc).mpr
        ((G.mem_neighborFinset p r.1).mp hpr).symm).symm
  have hle := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem hz'_not, hlift_card] at hle
  · dsimp only [p', N] at hle; omega
  · simp [hqz', hq'_not]

/-- Symmetric degree bound for `q`: if `q` has at least $2$ neighbors outside `B`, then `q` has
degree at least $4$ in `shrinkGraph G B p q z`. -/
private lemma four_le_degree_shrinkGraph_q {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {p q z v : V} (h : G.IsOnePendant B p q z v)
    (hq2 : 2 ≤ (G.neighborFinset q ∩ Bᶜ).card)
    [DecidableRel (shrinkGraph G B p q z).Adj] :
    4 ≤ (shrinkGraph G B p q z).degree
      ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩ := by
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, _, _, _, _, _, _⟩ := h
  let S := shrinkSet B p q z
  let p' : ↥(S : Set V) := ⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩
  let q' : ↥(S : Set V) := ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let z' : ↥(S : Set V) := ⟨z, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let N := G.neighborFinset q ∩ Bᶜ
  let liftN : Finset ↥(S : Set V) := Finset.univ.filter fun r ↦ r.1 ∈ N
  have hlift_card : liftN.card = N.card := by
    let f : ↥(S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : liftN.map f = N := by
      ext t; simp only [liftN, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro ht
        have htS : t ∈ S :=
          mem_shrinkSet.mpr (Or.inl (Finset.mem_compl.mp (Finset.mem_inter.mp ht).2))
        exact ⟨⟨t, htS⟩, ht, rfl⟩
    rw [← Finset.card_map f, hmap]
  have hp'_not : p' ∉ liftN := fun h' ↦
    Finset.mem_compl.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h').2).2 hpB
  have hz'_not : z' ∉ liftN := fun h' ↦
    Finset.mem_compl.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h').2).2 hzB
  have hpz' : p' ≠ z' := fun h' ↦ hpz (congrArg Subtype.val h')
  have hsub : insert p' (insert z' liftN) ⊆ (shrinkGraph G B p q z).neighborFinset q' := by
    intro r hr
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hrN
    · exact shrinkGraph_adj_of_mem_triple (by simp [q']) (by simp [p'])
        (fun h' ↦ hpq (congrArg Subtype.val h').symm)
    · exact shrinkGraph_adj_of_mem_triple (by simp [q']) (by simp [z'])
        (fun h' ↦ hqz (congrArg Subtype.val h'))
    · obtain ⟨hqr, hrc⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp hrN).2
      exact ((shrinkGraph_adj_of_mem_compl hpB hqB hzB hrc).mpr
        ((G.mem_neighborFinset q r.1).mp hqr).symm).symm
  have hle := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem hz'_not, hlift_card] at hle
  · dsimp only [q', N] at hle; omega
  · simp [hpz', hp'_not]

end MinimalPendantExtDeg

section BergJordanTheorem

/-- Strong-induction form of Berg–Jordán's $3$-admissibility theorem: every $3$-connected planar
circuit on `n ≥ 5` vertices has a $3$-admissible vertex avoiding any edge `ab` and vertex `c`. -/
private lemma exists_isThreeAdm_avoid_edge_vertex_aux.{u} :
    ∀ n : ℕ, 5 ≤ n →
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      Fintype.card V = n → G.IsPlanarCircuit → G.IsVertexConnected 3 →
      ∀ {a b : V}, G.Adj a b → ∀ c : V,
        ∃ w : V, G.IsThreeAdm w ∧ w ∉ ({a, b, c} : Finset V) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h5 V _ _ G hn hG h3 a b hab c
    classical
    by_cases hall : ∀ v : V, G.IsCircuitAdm v → G.IsThreeAdm v
    · -- Case A: every circuit-admissible vertex is $3$-admissible
      obtain ⟨w, hwadm, hwn⟩ := hG.exists_isCircuitAdm_avoid_edge_vertex h3 (by omega) hab c
      exact ⟨w, hall w hwadm, hwn⟩
    · -- Case B: some circuit-admissible vertex fails $3$-admissibility
      push Not at hall
      obtain ⟨v, hvcadm, hvnot3⟩ := hall
      obtain ⟨x, y, hxy_cadm⟩ := hvcadm
      have hnot3 : ¬ (G.oneReduce v x y).IsVertexConnected 3 := fun h3' ↦
        hvnot3 ⟨x, y, hxy_cadm, h3'⟩
      obtain ⟨B₀, p₀, q₀, z₀, h₀, hp₀, hq₀⟩ :=
        exists_isOnePendant_extDeg_of_not_threeConn hG h3 hxy_cadm hnot3
      obtain ⟨B, p, q, z, h, hGB3, hp2, hq2⟩ :=
        exists_minimal_threeConn_extDeg h3 h₀ hp₀ hq₀
      have ⟨hB4, hBlt, hpB, hqB, hzB, hpq, hpz, hqz, _, _, _, _, hGB, _⟩ := h
      -- Step 1: obtain a $3$-admissible vertex `w₁ ∈ B \ {p, q, z}`
      obtain ⟨w₁, hw₁B, hw₁p, hw₁q, hw₁z, hw₁_3⟩ :
          ∃ w₁ : V, w₁ ∈ B ∧ w₁ ≠ p ∧ w₁ ≠ q ∧ w₁ ≠ z ∧ G.IsThreeAdm w₁ := by
        by_cases hB4eq : B.card = 4
        · have h3_card : ({p, q, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hqz]; simp [hpq, hpz]
          have hsub : ({p, q, z} : Finset V) ⊆ B := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          have hpos : 0 < (B \ {p, q, z}).card := by
            rw [Finset.card_sdiff_of_subset hsub, hB4eq, h3_card]; omega
          obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hpos
          obtain ⟨hw₁B, hw₁n⟩ := Finset.mem_sdiff.mp hw₁
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₁n
          exact ⟨w₁, hw₁B, hw₁n.1, hw₁n.2.1, hw₁n.2.2,
            ⟨p, q, h.isThreeAdmAt_of_card_eq_four hG h3 hB4eq hw₁B hw₁n.1 hw₁n.2.1 hw₁n.2.2⟩⟩
        · have hB5 : 5 ≤ B.card := by omega
          have hBcard : Fintype.card ↥(B : Set V) = B.card :=
            Fintype.card_of_subtype B fun _ ↦ Finset.mem_coe
          have hpq_B : ((G.addEdge p q).induce (B : Set V)).Adj ⟨p, hpB⟩ ⟨q, hqB⟩ := by
            change (G.addEdge p q).Adj p q
            exact (G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩)
          obtain ⟨w₁', hw₁'adm, hw₁'n⟩ := ih B.card (by omega) hB5 hBcard hGB hGB3 hpq_B ⟨z, hzB⟩
          have hw₁p : w₁'.1 ≠ p := fun heq ↦ hw₁'n (by
            simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (Subtype.ext heq))
          have hw₁q : w₁'.1 ≠ q := fun heq ↦ hw₁'n (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Or.inl (Subtype.ext heq)))
          have hw₁z : w₁'.1 ≠ z := fun heq ↦ hw₁'n (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Or.inr (Subtype.ext heq)))
          exact ⟨w₁'.1, Finset.mem_coe.mp w₁'.2, hw₁p, hw₁q, hw₁z,
            h.isThreeAdm_of_induce hG h3 hB5 (Finset.mem_coe.mp w₁'.2)
              hw₁p hw₁q hw₁z hw₁'adm⟩
      -- Step 2: if `w₁ ∉ {a, b, c}`, return `w₁`
      by_cases hw₁_out : w₁ ∉ ({a, b, c} : Finset V)
      · exact ⟨w₁, hw₁_3, hw₁_out⟩
      · -- Step 3: otherwise `w₁ ∈ {a, b, c}`; find `w₂ ∈ Bᶜ \ {a, b, c}` via `shrinkGraph`
        push Not at hw₁_out
        let S := shrinkSet B p q z
        let Gt := shrinkGraph G B p q z
        have hGt_circ : Gt.IsPlanarCircuit := h.shrinkGraph_isPlanarCircuit hG
        have hGt_3 : Gt.IsVertexConnected 3 := h.shrinkGraph_isVertexConnected_three hG h3
        obtain ⟨hGt_card, hGt_5, hGt_lt'⟩ := h.shrinkGraph_card
        have hGt_lt : Fintype.card ↥(S : Set V) < n := by
          change Fintype.card ↥(shrinkSet B p q z : Set V) < n; omega
        have hpS : p ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inl rfl))
        have hqS : q ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))
        have hzS : z ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))
        have hdeg_p : 4 ≤ Gt.degree ⟨p, hpS⟩ := four_le_degree_shrinkGraph_of_extDeg h hp2
        have hdeg_q : 4 ≤ Gt.degree ⟨q, hqS⟩ := four_le_degree_shrinkGraph_q h hq2
        have hlift_w2 : ∀ w₂' : ↥(S : Set V), Gt.IsThreeAdm w₂' → w₂'.1 ≠ z →
            w₂'.1 ∈ Bᶜ ∧ G.IsThreeAdm w₂'.1 := by
          rintro ⟨w₂, hw₂⟩ hadm₂ hne_z
          have hdeg3 : Gt.degree ⟨w₂, hw₂⟩ = 3 := by
            obtain ⟨x', y', hxy'⟩ := hadm₂
            have := hxy'.1.1; rwa [natCard_neighborSet_eq_degree] at this
          have hne_p : w₂ ≠ p := fun heq ↦ by
            have : (⟨w₂, hw₂⟩ : ↥(S : Set V)) = ⟨p, hpS⟩ := Subtype.ext heq
            rw [this] at hdeg3; omega
          have hne_q : w₂ ≠ q := fun heq ↦ by
            have : (⟨w₂, hw₂⟩ : ↥(S : Set V)) = ⟨q, hqS⟩ := Subtype.ext heq
            rw [this] at hdeg3; omega
          have hw₂c : w₂ ∈ Bᶜ := by
            rcases mem_shrinkSet.mp (Finset.mem_coe.mp hw₂) with h1 | h1 | h1 | h1
            · exact Finset.mem_compl.mpr h1
            · exact (hne_p h1).elim
            · exact (hne_q h1).elim
            · exact (hne_z h1).elim
          exact ⟨hw₂c, h.isThreeAdm_of_shrinkGraph hG h3 hGB3 hw₂c hadm₂⟩
        have hzp_adj : Gt.Adj ⟨z, hzS⟩ ⟨p, hpS⟩ :=
          shrinkGraph_adj_of_mem_triple (by simp) (by simp)
            (fun h' ↦ hpz (congrArg Subtype.val h').symm)
        have hw₁_nbrs_B : ∀ u : V, G.Adj w₁ u → u ∈ B := by
          intro u hu
          by_contra huB
          have hsd : w₁ ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨hw₁B, by simp [hw₁p, hw₁q]⟩
          exact hw₁z (h.eq_zv_of_adj hsd (Finset.mem_compl.mpr huB) hu).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_out
        rcases hw₁_out with rfl | rfl | rfl
        · -- `w₁ = a`, so `a, b ∈ B`
          have hbB : b ∈ B := hw₁_nbrs_B b hab
          let c' : ↥(S : Set V) := if hc : c ∈ S then ⟨c, hc⟩ else ⟨z, hzS⟩
          obtain ⟨w₂', hadm₂, hw₂'n⟩ :=
            ih (Fintype.card ↥(S : Set V)) hGt_lt hGt_5 rfl hGt_circ hGt_3 hzp_adj c'
          have hne_z : w₂'.1 ≠ z := fun heq ↦ hw₂'n (by
            simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (Subtype.ext heq))
          obtain ⟨hw₂c, hw₂_3⟩ := hlift_w2 w₂' hadm₂ hne_z
          have hw₂B : w₂'.1 ∉ B := Finset.mem_compl.mp hw₂c
          refine ⟨w₂'.1, hw₂_3, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun heq ↦ hw₂B (heq ▸ hw₁B), fun heq ↦ hw₂B (heq ▸ hbB), fun heq ↦ ?_⟩
          have hcS : c ∈ S := heq ▸ Finset.mem_coe.mp w₂'.2
          exact hw₂'n (by
            simp only [c', hcS, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Or.inr (Subtype.ext heq)))
        · -- `w₁ = b`, so `a, b ∈ B`
          have haB : a ∈ B := hw₁_nbrs_B a hab.symm
          let c' : ↥(S : Set V) := if hc : c ∈ S then ⟨c, hc⟩ else ⟨z, hzS⟩
          obtain ⟨w₂', hadm₂, hw₂'n⟩ :=
            ih (Fintype.card ↥(S : Set V)) hGt_lt hGt_5 rfl hGt_circ hGt_3 hzp_adj c'
          have hne_z : w₂'.1 ≠ z := fun heq ↦ hw₂'n (by
            simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (Subtype.ext heq))
          obtain ⟨hw₂c, hw₂_3⟩ := hlift_w2 w₂' hadm₂ hne_z
          have hw₂B : w₂'.1 ∉ B := Finset.mem_compl.mp hw₂c
          refine ⟨w₂'.1, hw₂_3, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun heq ↦ hw₂B (heq ▸ haB), fun heq ↦ hw₂B (heq ▸ hw₁B), fun heq ↦ ?_⟩
          have hcS : c ∈ S := heq ▸ Finset.mem_coe.mp w₂'.2
          exact hw₂'n (by
            simp only [c', hcS, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Or.inr (Subtype.ext heq)))
        · -- `w₁ = c`, so `c ∈ B`
          by_cases habc : a ∉ B ∧ b ∉ B
          · have haS : a ∈ S := mem_shrinkSet.mpr (Or.inl habc.1)
            have hbS : b ∈ S := mem_shrinkSet.mpr (Or.inl habc.2)
            have hab_Gt : Gt.Adj ⟨a, haS⟩ ⟨b, hbS⟩ :=
              (shrinkGraph_adj_of_mem_compl hpB hqB hzB (Finset.mem_compl.mpr habc.1)).mpr hab
            obtain ⟨w₂', hadm₂, hw₂'n⟩ :=
              ih (Fintype.card ↥(S : Set V)) hGt_lt hGt_5 rfl hGt_circ hGt_3 hab_Gt ⟨z, hzS⟩
            have hne_z : w₂'.1 ≠ z := fun heq ↦ hw₂'n (by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact Or.inr (Or.inr (Subtype.ext heq)))
            obtain ⟨hw₂c, hw₂_3⟩ := hlift_w2 w₂' hadm₂ hne_z
            refine ⟨w₂'.1, hw₂_3, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun heq ↦ hw₂'n (by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                exact Or.inl (Subtype.ext heq)),
              fun heq ↦ hw₂'n (by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                exact Or.inr (Or.inl (Subtype.ext heq))),
              fun heq ↦ Finset.mem_compl.mp hw₂c (heq ▸ hw₁B)⟩
          · by_cases haB : a ∈ B
            · let b' : ↥(S : Set V) := if hb : b ∈ S then ⟨b, hb⟩ else ⟨z, hzS⟩
              obtain ⟨w₂', hadm₂, hw₂'n⟩ :=
                ih (Fintype.card ↥(S : Set V)) hGt_lt hGt_5 rfl hGt_circ hGt_3 hzp_adj b'
              have hne_z : w₂'.1 ≠ z := fun heq ↦ hw₂'n (by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                exact Or.inl (Subtype.ext heq))
              obtain ⟨hw₂c, hw₂_3⟩ := hlift_w2 w₂' hadm₂ hne_z
              have hw₂B : w₂'.1 ∉ B := Finset.mem_compl.mp hw₂c
              refine ⟨w₂'.1, hw₂_3, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun heq ↦ hw₂B (heq ▸ haB), fun heq ↦ ?_,
                fun heq ↦ hw₂B (heq ▸ hw₁B)⟩
              have hbS : b ∈ S := heq ▸ Finset.mem_coe.mp w₂'.2
              exact hw₂'n (by
                simp only [b', hbS, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
                exact Or.inr (Or.inr (Subtype.ext heq)))
            · have hbB : b ∈ B := by
                by_contra hbB'; exact habc ⟨haB, hbB'⟩
              have haS : a ∈ S := mem_shrinkSet.mpr (Or.inl haB)
              obtain ⟨w₂', hadm₂, hw₂'n⟩ :=
                ih (Fintype.card ↥(S : Set V)) hGt_lt hGt_5 rfl hGt_circ hGt_3 hzp_adj ⟨a, haS⟩
              have hne_z : w₂'.1 ≠ z := fun heq ↦ hw₂'n (by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                exact Or.inl (Subtype.ext heq))
              obtain ⟨hw₂c, hw₂_3⟩ := hlift_w2 w₂' hadm₂ hne_z
              have hw₂B : w₂'.1 ∉ B := Finset.mem_compl.mp hw₂c
              refine ⟨w₂'.1, hw₂_3, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun heq ↦ hw₂'n (by
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact Or.inr (Or.inr (Subtype.ext heq))),
                fun heq ↦ hw₂B (heq ▸ hbB),
                fun heq ↦ hw₂B (heq ▸ hw₁B)⟩

/-- Berg–Jordán's $3$-Admissibility Theorem: every $3$-connected planar circuit `G` on at least $5$
vertices, given any edge `ab` and any vertex `c`, admits a $3$-admissible vertex `w ∉ {a, b, c}`. -/
theorem IsPlanarCircuit.exists_isThreeAdm_avoid_edge_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V)
    {a b : V} (hab : G.Adj a b) (c : V) :
    ∃ w : V, G.IsThreeAdm w ∧ w ∉ ({a, b, c} : Finset V) :=
  exists_isThreeAdm_avoid_edge_vertex_aux (Fintype.card V) h5 rfl hG h3 hab c

/-- Every $3$-connected planar circuit `G` on at least $5$ vertices admits a $3$-admissible vertex
outside any given edge `ab`. -/
theorem IsPlanarCircuit.exists_isThreeAdm_avoid_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V)
    {a b : V} (hab : G.Adj a b) :
    ∃ w : V, G.IsThreeAdm w ∧ w ≠ a ∧ w ≠ b := by
  obtain ⟨w, hadm, hwn⟩ := hG.exists_isThreeAdm_avoid_edge_vertex h3 h5 hab a
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
  exact ⟨w, hadm, hwn.1, hwn.2.1⟩

/-- Every $3$-connected planar circuit `G` on at least $5$ vertices has at least two distinct
$3$-admissible vertices. -/
theorem IsPlanarCircuit.exists_two_isThreeAdm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.IsThreeAdm w₁ ∧ G.IsThreeAdm w₂ := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨a, _⟩ := hne
  have hdeg3 : 3 ≤ G.degree a := hG.three_le_degree a
  obtain ⟨b, hb⟩ := Finset.card_pos.mp
    (by rw [G.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset a).card)
  have hab : G.Adj a b := (G.mem_neighborFinset a b).mp hb
  obtain ⟨w₁, hadm₁, _⟩ := hG.exists_isThreeAdm_avoid_edge_vertex h3 h5 hab a
  obtain ⟨w₂, hadm₂, hwn₂⟩ := hG.exists_isThreeAdm_avoid_edge_vertex h3 h5 hab w₁
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn₂
  exact ⟨w₁, w₂, Ne.symm hwn₂.2.2, hadm₁, hadm₂⟩

end BergJordanTheorem

end SimpleGraph
